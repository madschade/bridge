"""Expansion: turn declarations into the graph, proving obligations as it goes.

The compiler does a forward closure over the auction space. At each position it
asks `legal_calls()` what the laws of bridge permit, then asks the active rule
set what each one means. Nothing is enumerated by hand, so "comprehensive to
every bid a player can make" is a property of the algorithm rather than a
promise about how carefully someone typed.

Three things keep that tractable:

1. **Only the system's own calls become nodes.** A legal call with no rule is
   not part of the system, so it is not in the graph, and only the calls a
   rule produces branch.

2. **Subtrees are shared.** Positions with equal `State.key()` under the same
   rule set are compiled once and referenced, making the output a DAG rather
   than a copy of the Stayman answers under every auction that asks.

3. **Depth is bounded** by the auction finishing (three passes) and by
   `max-depth` as a backstop.

Every seat goes through `_expand_seat`. Both partnerships play the same system,
so at each position the compiler asks which `on` situation the state is in
(`_dispatch`) and applies that rule set, whichever side is to call. The
opponents' calls, passes included, come out of the same rules — no author ever
writes an opponent layer.

Proof obligations, all exact over the 21,280 hand classes:

  * *satisfiable* — a rule's own constraint must admit at least one hand, or
    the compiler errors. A rule that contradicts what its seat has already
    shown is skipped at that position; `cover` catches any hands the skip
    leaves without a call.
  * *total* — where a rule set declares `cover`, its branches must account for
    every hand that can reach the position, intersected with the set's
    `domain`. Failure prints witness hands.
  * *disjoint* — two sibling rules matching the same hand at equal priority is
    reported, since file order is not a bidding rule.
"""

from __future__ import annotations

import collections
import hashlib
from dataclasses import dataclass, field, replace

from bidc.core.hands.constraints.constraint import Constraint
from bidc.core.hands.masks import bounds, hcp_ceiling_mask, min_hcp, popcount, witnesses
from bidc.core.hands.metrics import Length
from bidc.core.hands.models import Bounds
from bidc.core.lang.call_rule import CallRule
from bidc.core.lang.errors import Loc, SourceError
from bidc.core.lang.expr import Env, parse_constraint
from bidc.core.lang.forces import Force
from bidc.core.lang.guard import Guard, parse_guard
from bidc.core.lang.invocation import Invocation
from bidc.core.lang.program import Program
from bidc.core.lang.roles import ROLES
from bidc.core.lang.rule_set import RuleSet
from bridgetypes.calls import PASS, Bid, Call, parse_call
from bridgetypes.deck import DECK_HCP
from bridgetypes.suits import Strain

from .conditions import Conditions, Slot, compare
from .hands import honours
from .matcher import Matcher
from .state import State, initial

#: Every condition a rule's `if` can test, besides comparing two words.
RULE_IF = Conditions()


@RULE_IF("contested")
def _contested(st: State) -> bool:
    return st.contested


@RULE_IF("uncontested")
def _uncontested(st: State) -> bool:
    return not st.contested


# The other side has made no *bid* (a double is allowed): bids keep their
# meanings over a double, so rules split on this, not on `contested`.
@RULE_IF("no-intervening-bid")
def _no_intervening_bid(st: State) -> bool:
    return not st.auction.bids_by(side=st.side.other)


@RULE_IF("intervening-bid")
def _intervening_bid(st: State) -> bool:
    return bool(st.auction.bids_by(side=st.side.other))


@RULE_IF("fit")
def _fit(st: State) -> bool:
    return st.has_fit


@RULE_IF("fit", Slot.WORD)
def _fit_in(st: State, suit: str) -> bool:
    return st.agreed_trump == suit.upper()


@RULE_IF("forcing")
def _forcing(st: State) -> bool:
    return st.force in (Force.FORCING, Force.GAME_FORCING)


@RULE_IF("asking")
def _asking(st: State) -> bool:
    return st.asking is not None


@RULE_IF("asking", Slot.WORD)
def _asking_named(st: State, name: str) -> bool:
    return st.asking == name


@RULE_IF("flag", Slot.WORD)
def _flag(st: State, name: str) -> bool:
    return name in st.flags


@RULE_IF("level", Slot.COUNT)
def _level(st: State, count: str) -> bool:
    return compare(st.standing_level, count)


@RULE_IF("level", Slot.WORD, Slot.WORD)
def _level_spaced(st: State, op: str, n: str) -> bool:
    return compare(st.standing_level, op + n)


# The width of partner's shown range: narrow after a limit bid.
@RULE_IF("partner-range", Slot.COUNT)
def _partner_range(st: State, count: str) -> bool:
    return compare(st.partner_range, count)


@RULE_IF("depth", Slot.COUNT)
def _depth(st: State, count: str) -> bool:
    return compare(st.depth, count)


# How many suits the other side has naturally shown.
@RULE_IF("their-suits", Slot.COUNT)
def _their_suits(st: State, count: str) -> bool:
    return compare(len(st.suits.of(st.side.other)), count)


# Whether the other side has naturally shown this suit.
@RULE_IF("they-showed", Slot.WORD)
def _they_showed(st: State, suit: str) -> bool:
    return suit.upper() in st.suits.of(st.side.other)


@RULE_IF("role", Slot.WORD)
def _role(st: State, name: str) -> bool:
    return st.role.value == name


def if_vocabulary() -> tuple[str, ...]:
    """Every condition a rule's `if` can test by name."""
    return RULE_IF.vocabulary()


ERROR, WARN, INFO = "error", "warning", "info"
SYSTEM, OPPONENT = "system", "opponent"


@dataclass(slots=True)
class Diagnostic:
    level: str
    message: str
    loc: Loc | None = None
    path: str = ""
    hint: str = ""

    def render(self) -> str:
        head = f"{self.loc}: " if self.loc else ""
        out = f"{head}{self.level}: {self.message}"
        if self.path:
            out += f"\n     at: {self.path}"
        if self.hint:
            out += f"\n   hint: {self.hint}"
        return out


class _Universe:
    """Which universe a position is proved over (see `honours.py`).

    The coarse one, unless a rule there says which suit an honour is in: then
    the hands that can reach the position, refined by where their top honours
    are (`honours.Local`), with the position's coarse masks lifted into it and
    what a call shows projected back out for the state.
    """

    def __init__(self, local: honours.Local | None = None) -> None:
        self.local = local

    def mask(self, c: Constraint) -> int:
        return c.local_mask(self.local) if self.local else c.mask()

    def lift(self, coarse: int) -> int:
        return self.local.lift(coarse) if self.local else coarse

    def project(self, m: int) -> int:
        return self.local.project(m) if self.local else m

    def catchall(self, gap: int) -> Constraint:
        if self.local:
            return Constraint.catchall(self.local.project(gap), gap)
        return Constraint.catchall(gap)

    def witnesses(self, m: int, limit: int = 3) -> list[str]:
        if self.local:
            return self.local.witnesses(m, limit)
        return [str(w) for w in witnesses(m, limit)]


_COARSE = _Universe()


@dataclass(slots=True)
class OutNode:
    """One node in the compiled graph. `children` are node ids (a DAG)."""

    id: str
    call: Call
    when: Constraint
    display: str
    promises: list[str] = field(default_factory=list)
    denies: list[str] = field(default_factory=list)
    why: str = ""
    follow_up: str = ""
    convention: str = ""
    instruction: str = ""
    priority: int | None = None
    kind: str = SYSTEM
    children: list[str] = field(default_factory=list)
    #: The first path on which this node was compiled, for diagnostics.
    sample_path: str = ""
    #: Where it came from: the rule, and the situation that chose its rule set.
    #: For `explain`; not exported.
    rule_loc: str = ""
    situation_loc: str = ""


@dataclass(slots=True)
class Graph:
    nodes: dict[str, OutNode] = field(default_factory=dict)
    roots: list[str] = field(default_factory=list)
    diagnostics: list[Diagnostic] = field(default_factory=list)
    reused: int = 0

    def add(self, node: OutNode) -> str:
        self.nodes[node.id] = node
        return node.id

    @property
    def errors(self) -> list[Diagnostic]:
        return [d for d in self.diagnostics if d.level == ERROR]

    @property
    def warnings(self) -> list[Diagnostic]:
        return [d for d in self.diagnostics if d.level == WARN]

    def counts(self) -> dict[str, int]:
        out = {SYSTEM: 0, OPPONENT: 0}
        for n in self.nodes.values():
            out[n.kind] += 1
        return out


def position_id(st: State) -> str:
    """A position's id: its sharing key, which is everything the rest of the
    auction can depend on. Auctions reaching the same position share it."""
    return hashlib.blake2b(repr(st.key()).encode(), digest_size=8).hexdigest()


def node_id(st: State, call: Call) -> str:
    """A node's id, derived from what it is: the position (its sharing key) and
    the call. Equal positions make equal calls, so the id is the same in every
    worker that compiles it, and the same across runs. Nothing has to be
    renumbered when pieces of the graph are combined, and a subtree two workers
    both compiled merges into one."""
    raw = repr((st.key(), call.segment)).encode()
    return hashlib.blake2b(raw, digest_size=8).hexdigest()


class Expander:
    def __init__(self, program: Program) -> None:
        self.p = program
        self.graph = Graph()
        self._memo: dict[tuple, list[str]] = {}
        self._guard_cache: list[tuple[Guard, RuleSet]] | None = None
        #: Guards that can match, by (role, answer awaited): see `_candidates`.
        self._candidate_cache: dict[tuple[object, str | None], list[tuple[Guard, RuleSet]]] = {}
        self._cache: dict[tuple[str, str | None, Bounds | None], Constraint] = {}
        self._defs = self._resolve_defs()
        #: Positions no situation describes: (signature, sample path). The
        #: signature is what an `on` guard would have to say to cover it, which
        #: makes the report a work list rather than a count.
        self.unfinished: list[tuple[str, str]] = []
        #: The position each `unfinished` entry stands for, in step with it.
        self.gap_positions: list[str] = []
        #: Each bare `else` rule seen: [rule, call, first path, ever emitted].
        self._else_used: dict = {}
        #: Each rule that matched somewhere: [rule, call, first path, the
        #: higher-priority siblings that took its hands, ever made].
        self._rule_made: dict = {}
        #: Parallel compilation (see `parallel.py`). A job compiles the subtree
        #: below one position: `prefix` is the auction leading to it, followed one
        #: call at a time without compiling the alternatives or re-running the
        #: proofs there (the job that owns those positions does both). `budget`
        #: caps the nodes a job builds; past it, positions not yet started are
        #: `delegated` — left for a job of their own — rather than compiled.
        #: The parent checks the root once with `no_recurse`, emitting the
        #: openings without compiling below them.
        self.prefix: tuple[str, ...] = ()
        self.budget: int | None = None
        self.delegated: list[str] = []
        self.no_recurse = False
        #: Rule sets without `cover` that left some hands with no call, keyed by
        #: the set's location: [set, positions, first path, first uncovered mask].
        self.partial: dict = {}
        #: Paths already recorded, so the dedup check stays O(1) as the list grows.
        self._gap_positions: set[str] = set()
        self.depth_capped: list[str] = []
        self._seen_diag: set[tuple] = set()
        #: Set by `compile_parallel` on the expander it merges into: how many
        #: jobs ran, and how many nodes two jobs built differently.
        self.jobs_run = 0
        self.merge_conflicts = 0

    # -- setup ------------------------------------------------------------

    def _resolve_defs(self) -> dict[str, Constraint]:
        """Parse `def` shorthands, allowing one to reference another."""
        out: dict[str, Constraint] = {}
        pending = dict(self.p.defs)
        while pending:
            progressed = False
            for name, d in list(pending.items()):
                try:
                    out[name] = parse_constraint(d.body, Env(defs=out), d.loc)
                except SourceError:
                    continue
                del pending[name]
                progressed = True
            if not progressed:
                # Re-parse one to surface the real error (unknown name or cycle).
                name, d = next(iter(pending.items()))
                parse_constraint(d.body, Env(defs=out), d.loc)
                raise SourceError(d.loc, f"`def` cycle involving {name!r}")
        return out

    def _constraint(
        self, src: str, trump: str | None, loc: Loc | None, st: State | None = None
    ) -> Constraint:
        """Parse a rule's constraint. With a position, the `team-` metrics resolve
        against what partner has shown there; partner's bounds join the cache key
        only for a rule that uses them, so every other rule still parses once."""
        partner = self._partner_bounds(st) if st is not None and "team" in src else None
        key = (src, trump, partner)
        hit = self._cache.get(key)
        if hit is None:
            env = Env(defs=self._defs, trump=trump, partner=partner)
            hit = parse_constraint(src, env, loc)
            self._cache[key] = hit
        return hit

    @staticmethod
    def _partner_bounds(st: State) -> Bounds:
        """What partner can hold here: partner's own accumulated promise, capped
        by the deck — forty points less what the other three seats have shown at
        a minimum. After a 22+ opening the two defenders hold at most eighteen
        between them, whatever each one's own calls allow.

        Sound to share on: the sharing key holds all four seats' promises, so
        two positions with one key read the same deck.
        """
        others = sum(min_hcp(c.mask()) for s, c in st.shown.items() if s is not st.partner_seat)
        mask = st.partners.mask() & hcp_ceiling_mask(max(0, DECK_HCP - others))
        return bounds(mask or st.partners.mask())

    def _diag(self, level: str, msg: str, loc: Loc | None, path: str, hint: str) -> None:
        # One report per (rule, kind of problem); a shared subtree would
        # otherwise report the same authoring mistake hundreds of times.
        key = (level, msg, loc)
        if key in self._seen_diag:
            return
        self._seen_diag.add(key)
        self.graph.diagnostics.append(Diagnostic(level, msg, loc, path, hint))

    def error(self, msg: str, loc: Loc | None = None, path: str = "", hint: str = "") -> None:
        self._diag(ERROR, msg, loc, path, hint)

    def warn(self, msg: str, loc: Loc | None = None, path: str = "", hint: str = "") -> None:
        self._diag(WARN, msg, loc, path, hint)

    # -- entry ------------------------------------------------------------

    def run(self) -> Graph:
        self.expand_root()
        return self.finish()

    def expand_root(self) -> list[str]:
        """Compile from the root, without the end-of-run reports."""
        if self.p.root is None:
            raise SourceError(None, "no `open` declaration: nothing to compile")
        self.graph.roots = self._expand_seat(initial(), self.p.root)
        return self.graph.roots

    def finish(self) -> Graph:
        """Append the end-of-run reports: gaps, partial rule sets, dead `else`s,
        positions cut at max-depth."""
        if self.unfinished:
            self.graph.diagnostics.append(Diagnostic(WARN, self._gap_report(), hint=""))
        if self.partial:
            self.graph.diagnostics.append(Diagnostic(WARN, self._partial_report(), hint=""))
        for r, call, path, by, made in self._rule_made.values():
            if not made:
                self.warn(
                    f"{call.segment} is never chosen anywhere it applies: a "
                    f"higher-priority call ({', '.join(by)}) takes every hand",
                    r.loc,
                    path,
                    "raise its priority, or narrow the sibling",
                )
        for r, call, path, used in self._else_used.values():
            if not used:
                self.warn(
                    f"`else` on {call.segment} is unreachable everywhere it applies: "
                    "the other rules always claim every hand",
                    r.loc,
                    path,
                    "remove it, or narrow a sibling",
                )
        if self.depth_capped:
            self.graph.diagnostics.append(
                Diagnostic(
                    INFO,
                    f"{len(self.depth_capped)} position(s) stopped at max-depth {self.p.max_depth}",
                    hint=f"first: {self.depth_capped[0]}",
                )
            )
        return self.graph

    def _gap_report(self) -> str:
        """The authoring queue: which situations are missing, worst first."""

        groups: dict[str, list[str]] = collections.defaultdict(list)
        for sig, path in self.unfinished:
            groups[sig].append(path)

        def rank(item: tuple[str, list[str]]) -> tuple:
            sig, paths = item
            # A gap after a forcing call cannot be a legitimate end to the
            # auction, so it comes first however few positions it covers.
            return (0 if "forcing" in sig else 1, -len(paths))

        lines = [
            f"{len(self.unfinished)} position(s) have no rule "
            f"({len(groups)} distinct situations to write)"
        ]
        for sig, paths in sorted(groups.items(), key=rank):
            lines.append(f"       {len(paths):>5}  {sig}")
            lines.append(f"              e.g. {paths[0]}")
        return "\n".join(lines)

    def _partial_report(self) -> str:
        """Rule sets that apply but leave some hands without a call."""
        rows = sorted(self.partial.values(), key=lambda e: -e[1])
        total = sum(e[1] for e in rows)
        lines = [
            f"{total} position(s) leave some hands without a call "
            f"({len(rows)} rule set(s) without `cover`)"
        ]
        for rs, n, path, gap in rows:
            where = rs.guard or rs.name
            lines.append(f"       {n:>5}  {rs.loc}: {where}")
            lines.append(
                f"              e.g. {path}: {', '.join(str(w) for w in witnesses(gap, 2))}"
            )
        return "\n".join(lines)

    # -- situation dispatch ------------------------------------------------

    def _guards(self) -> list[tuple[Guard, RuleSet]]:
        """Parsed situation guards, most specific first.

        Sorted once. More clauses means more specific, and the most specific
        match wins — so a rule set for "responder, partner opened a major, we
        are in a competitive auction" takes precedence over one for "responder".
        """
        if self._guard_cache is None:
            pairs = [(parse_guard(rs.guard, rs.loc), rs) for rs in self.p.situations]
            pairs.sort(key=lambda pr: -pr[0].specificity)
            self._guard_cache = pairs
        return self._guard_cache

    def _candidates(self, role: object, asking: str | None) -> list[tuple[Guard, RuleSet]]:
        """The guards that can match a position with this role and this answer
        awaited, most specific first.

        A guard is a conjunction, so one naming a role (`responder`) holds only
        when the seat to call has that role, and one naming `asking <name>` only
        while that answer is awaited. Every other guard is still tested in full;
        this only skips the ones whose own clauses rule them out, so the match,
        and the order guards are tried in, are what a full scan gives."""
        key = (role, asking)
        hit = self._candidate_cache.get(key)
        if hit is None:
            hit = []
            for guard, rs in self._guards():
                needs_role = {ROLES[c] for c in guard.clauses if c in ROLES}
                if needs_role and needs_role != {role}:
                    continue
                needs = [c.split()[1] for c in guard.clauses if c.startswith("asking ")]
                if any(n != asking for n in needs):
                    continue
                if "asking" in guard.clauses and asking is None:
                    continue
                hit.append((guard, rs))
            self._candidate_cache[key] = hit
        return hit

    def _dispatch(self, st: State) -> RuleSet | None:
        """The rule set describing this position, or None if none does.

        Nothing names a successor; the compiler asks which situation the
        position is in.
        """
        # A specific agreement outranks a general principle: `fallback` sets are
        # considered only where no other situation matches.
        best = self._best_match(st, fallback=False) or self._best_match(st, fallback=True)
        if not best:
            return None
        if len(best) > 1:
            names = " / ".join(str(g) for g, _, _ in best)
            self.error(
                "two situations match this position equally specifically",
                best[1][1].loc,
                st.auction.path,
                f"ambiguous between: {names}\n"
                "         add a condition to one so the compiler has a reason "
                "to prefer it",
            )
        _, rs, bindings = best[0]
        return rs.bind_situation(bindings)

    def _best_match(
        self, st: State, *, fallback: bool
    ) -> list[tuple[Guard, RuleSet, dict[str, str]]]:
        """The most specific matching situations of one kind (all of them, if tied)."""
        best: list[tuple[Guard, RuleSet, dict[str, str]]] = []
        best_spec = -1
        matcher = Matcher(st)
        for guard, rs in self._candidates(st.role, st.asking):
            if rs.fallback is not fallback:
                continue
            if guard.specificity < best_spec:
                break  # sorted: nothing further can tie the best
            try:
                bindings = matcher.match(guard)
            except SourceError as e:
                self.error(e.message, e.loc or rs.loc, st.auction.path, e.hint)
                continue
            if bindings is None:
                continue
            if guard.specificity > best_spec:
                best_spec, best = guard.specificity, [(guard, rs, bindings)]
            else:
                best.append((guard, rs, bindings))
        return best

    def _resolve(self, inv: Invocation) -> RuleSet:
        return self.p.lookup(inv.name, inv.loc).bind_invocation(inv)

    def _splice(self, rs: RuleSet, seen: tuple[str, ...] = ()) -> list[CallRule]:
        """Expand set-level `use` so a ladder's branches appear inline.

        A spliced branch inherits the ladder's `domain` (conjoined into its own
        rule) and its `trump` (so bare `sp` resolves), which is what lets one
        `ladder major-raise(M, step)` serve hearts and spades at any level.
        """
        out: list[CallRule] = []
        for r in rs.rules:
            if isinstance(r, CallRule):
                out.append(self._contextualise(r, rs.trump, ""))
                continue
            inv = r.invocation
            if inv.name in seen:
                self.error(f"`use` cycle: {' -> '.join((*seen, inv.name))}", inv.loc)
                continue
            sub = self._resolve(inv)
            for child in self._splice(sub, (*seen, inv.name)):
                out.append(self._contextualise(child, sub.trump or rs.trump, sub.domain))
        return out

    @staticmethod
    def _contextualise(r: CallRule, trump: str, domain: str) -> CallRule:
        """Fold an enclosing set's trump and domain into one rule."""
        if not trump and not domain:
            return r
        when = r.when
        if domain:
            when = f"({domain}), ({when})" if when.strip() else domain
        sets = set(r.sets)
        if trump:
            sets = {s for s in sets if not s.startswith("__trump__")} | {f"__trump__{trump}"}
        return replace(r, when=when, sets=sets)

    def _priority(self, r: CallRule) -> int:
        """Resolve a rule's priority, which may have arrived as a parameter."""
        if not r.priority:
            return 0
        try:
            return int(r.priority)
        except ValueError:
            self.error(
                f"priority {r.priority!r} is not a number",
                r.loc,
                "",
                "priority takes an integer, or a {param} bound to one",
            )
            return 0

    @staticmethod
    def _rule_trump(r: CallRule, fallback: str | None) -> str | None:
        for f in r.sets:
            if f.startswith("__trump__"):
                return f.removeprefix("__trump__") or fallback
        return fallback

    # -- memoised dispatch -------------------------------------------------

    def _share_key(self, st: State, active: RuleSet | None) -> tuple:
        return (
            st.key(),
            (active.name, active.domain, active.trump) if active else None,
        )

    def _expand(self, st: State, active: RuleSet | None) -> list[str]:
        """Compile the children of `st`, sharing an already-compiled subtree."""
        if st.auction.finished or st.auction.only_passes:
            # `only_passes` is not a gap: nobody has opened, so the next seat is
            # at the root. It is resolved there, not compiled again here.
            return []
        if st.depth >= self.p.max_depth:
            self.depth_capped.append(st.auction.path)
            return []

        if st.depth < len(self.prefix):
            # On the way to this job's position: only the prefix call is
            # followed, so the result is partial and must not be shared.
            return self._expand_seat(st, active)
        if (
            self.budget is not None
            and st.depth > len(self.prefix)
            and len(self.graph.nodes) >= self.budget
        ):
            # Over budget: a job of its own compiles this position. Not
            # remembered, so nothing here reuses the empty placeholder.
            self.delegated.append(st.auction.path)
            return []

        key = self._share_key(st, active)
        hit = self._memo.get(key)
        if hit is not None:
            self.graph.reused += 1
            if not hit:
                self._record_gap(st)
            return hit
        # Reserve the slot before recursing, so a convergent auction shares
        # rather than recursing forever.
        self._memo[key] = []

        ids = self._expand_seat(st, active)
        self._memo[key] = ids
        if not ids:
            self._record_gap(st)
        return ids

    # -- gaps and seats ---------------------------------------------------

    def _record_gap(self, st: State) -> None:
        """This position has no continuation, so no node is emitted below it.

        The auction simply stops here and the gap is recorded. Nothing is
        invented: a placeholder `pass` would ship a guess as advice and make
        this diagnostic indistinguishable from content.

        A gap after a *forcing* call is worse than one after a natural stopping
        point — the auction cannot legitimately end there — so the signature
        records it and the report ranks those first.
        """
        if st.auction.finished:
            return
        if not (st.mine.mask() & st.dealable()):
            # No hand this seat could hold reaches here — what the four seats
            # have shown adds up to more than the deck. Not a hole in the
            # system: a position that cannot occur.
            return
        # Once per position, not per auction reaching it: a shared subtree's
        # gaps would otherwise be listed under whichever auctions happened to
        # compile it, which depends on the walk order (and, in parallel, on
        # where the work was split).
        pos = position_id(st)
        if pos in self._gap_positions:
            return
        self._gap_positions.add(pos)
        bits = [st.role.value]
        if st.contested:
            bits.append("contested")
        if st.force in (Force.FORCING, Force.GAME_FORCING):
            bits.append("after a forcing call")
        elif st.force is Force.INVITATIONAL:
            bits.append("after an invitation")
        if st.has_fit:
            bits.append("with a fit")
        bits.append(f"turn {self._our_turn(st)}")
        self.unfinished.append((", ".join(bits), st.auction.path))
        self.gap_positions.append(pos)

    @staticmethod
    def _our_turn(st: State) -> int:
        """Which of this seat's turns this is (1 = its first call)."""
        return sum(1 for i in range(len(st.auction.calls)) if st.auction.seat_of(i) is st.seat) + 1

    def _expand_seat(self, st: State, active: RuleSet | None) -> list[str]:
        """Compile one seat's calls — either side's.

        Both partnerships play the same system, so the same situations apply at
        every seat and the roles in a guard are read relative to whoever is to
        call.

        `active` is the matching situation's rule set, or None when no situation
        describes this position — a gap in the system, not the end of the auction.
        """
        if active is None:
            return []

        legal = st.auction.legal_calls()
        legal_segments = {c.segment for c in legal}
        rules = self._splice(active)

        dealable = st.dealable()
        # The hands this seat can still hold: what its own calls allow, within
        # what the deck leaves it.
        holdable = st.mine.mask() & dealable
        matched: list[tuple[CallRule, Call, Constraint]] = []
        catchall: tuple[CallRule, Call] | None = None
        for r in rules:
            if r.guard and not self._guard_holds(r.guard, st):
                continue
            call = self._pattern_to_call(r, st)
            if call is None or call.segment not in legal_segments:
                # A rule that cannot apply here is not an error: the same block
                # serves many positions, and a 2-level bid is simply unavailable
                # once the auction has gone higher.
                continue
            clash = next((r2 for r2, c, _ in matched if c.segment == call.segment), None)
            if clash is not None:
                # A call has one meaning per situation. Two rules for it means
                # the second is silently discarded, which is how a correct rule
                # can vanish without trace — merge them into one disjunction.
                self.warn(
                    f"{call.segment} already has a rule in this situation; this one is discarded",
                    r.loc,
                    st.auction.path,
                    f"the surviving rule is at {clash.loc}. A call means one thing "
                    "per situation: combine them with `|` instead of writing two "
                    "rules.",
                )
                continue

            trump = self._rule_trump(r, st.agreed_trump)
            try:
                promise = self._constraint(r.when, trump, r.loc, st)
            except SourceError as e:
                self.error(e.message, e.loc, st.auction.path, e.hint)
                continue

            if r.is_else and not r.when.strip():
                # `else` with no constraint of its own: the hands no sibling
                # claims. Resolved after the siblings are known.
                catchall = (r, call)
                continue

            if not promise.satisfiable() and "team" in r.when:
                # A partnership total this partner has already settled — game
                # values on the table, a ceiling already passed. The rule does
                # not apply here, exactly as one the seat cannot hold.
                continue

            if not promise.satisfiable():
                # The constraint contradicts itself — `hcp 15-17, hcp 20-21` and
                # the like. No position can rescue that, so it is an authoring bug
                # wherever it appears.
                self.error(
                    f"{call.segment} has a rule no hand can satisfy",
                    r.loc,
                    st.auction.path,
                    f"the rule reads: {promise}",
                )
                continue

            if not st.mine.conjoin(promise).satisfiable() or not (promise.mask() & holdable):
                # Satisfiable in itself, but by no hand this seat can actually
                # hold: one its own calls have ruled out, or one the deck rules
                # out given what the other three have shown — or the two
                # together, which is why the test is on their intersection (after a 22+ opening
                # and a 10+ overcall the fourth hand holds at most eight). That
                # is ordinary: a rule set serves many positions and the hands
                # reaching them differ. Skipped rather than reported, so no node
                # is made for a call nobody here can make — if the skip leaves
                # hands with no call, `cover` says so.
                continue

            matched.append((r, call, promise))

        # Proved over the refined universe where a rule says which suit an
        # honour is in, over the coarse one everywhere else.
        refined = any(p.has_honours() for _, _, p in matched)
        u = _Universe(honours.Local(holdable)) if refined else _COARSE
        holdable = u.lift(holdable)
        reachable = u.lift(st.dealable() & self._domain_mask(active))

        if catchall is not None:
            r, call = catchall
            claimed = 0
            for _, _, p in matched:
                claimed |= u.mask(p)
            gap = reachable & ~claimed
            # At a position where every hand is already claimed the catch-all is
            # not emitted: it would be an empty rule the matcher never chooses.
            # That is ordinary for a rule set serving many positions — opposite
            # 22+ there is always a game, so the "stop" catch-all never fires
            # there. It is only dead code if that is true everywhere, which
            # `run` reports once the walk is done.
            self._else_used.setdefault(r.loc, [r, call, st.auction.path, False])
            if gap != 0:
                self._else_used[r.loc][3] = True
                matched.append((r, call, u.catchall(gap)))

        if st.depth >= len(self.prefix):
            self._check_coverage(st, active, matched, reachable, u)
            self._check_else(st, matched, reachable, u)
            self._check_disjoint(st, matched, u)

        made = self._chosen(st, matched, holdable, u)

        if st.depth < len(self.prefix):
            # On the way to this job's position, only the prefix call is
            # followed. Filtered here, not earlier: every sibling must still
            # count towards what the catch-all leaves, or the prefix call's
            # meaning — and so its id — would differ from the full compile's.
            made = [m for m in made if m[1].segment == self.prefix[st.depth]]

        # Only the calls the system makes become nodes. A legal call with no rule
        # is not part of the system, so it does not belong in the system's graph.
        where = str(active.loc) if active.loc else ""
        return [self._emit_system(st, r, c, p, chosen, where) for r, c, p, chosen in made]

    def _chosen(
        self,
        st: State,
        matched: list[tuple[CallRule, Call, Constraint]],
        holdable: int,
        u: _Universe,
    ) -> list[tuple[CallRule, Call, Constraint, int]]:
        """Each call with the hands that actually choose it.

        A consumer picks the highest-priority match, so a hand a higher-priority
        sibling claims never makes this call: a 15-17 balanced hand inside 1D's
        rule opens 1NT. What the call shows partner — what its seat is known to
        hold from here on — is its rule less those hands. That is what lets a
        rule be written broadly and leave the carve-outs to `priority`, without
        the positions after it having to cover hands that cannot reach them.

        The hands chosen are returned over the coarse universe, whichever one the
        position was proved over: they become the seat's state.

        A call every hand of which a sibling takes is never made here, so like a
        rule the seat cannot hold, it gets no node. A rule for which that is true everywhere
        it applies is reported at the end of the run.
        """
        prios = [self._priority(r) for r, _, _ in matched]
        masks = [u.mask(p) for _, _, p in matched]
        out = []
        for i, (r, call, promise) in enumerate(matched):
            taken = 0
            for j in range(len(matched)):
                if prios[j] > prios[i]:
                    taken |= masks[j]
            chosen = masks[i] & ~taken
            if chosen & holdable:
                out.append((r, call, promise, u.project(chosen)))
                entry = self._rule_made.setdefault(r.loc, [r, call, st.auction.path, [], True])
                entry[4] = True
            elif r.loc not in self._rule_made:
                by = [
                    c.segment
                    for j, (_, c, _) in enumerate(matched)
                    if prios[j] > prios[i] and masks[j] & masks[i] & holdable
                ]
                self._rule_made[r.loc] = [r, call, st.auction.path, by, False]
        return out

    def _emit_system(
        self,
        st: State,
        r: CallRule,
        call: Call,
        promise: Constraint,
        chosen: int,
        situation_loc: str = "",
    ) -> str:
        node = OutNode(
            id=node_id(st, call),
            call=call,
            # Emitted at every seat: the constraint is what the call showed,
            # whichever side made it.
            when=promise,
            display=r.alias or call.display,
            promises=list(r.shows),
            denies=list(r.denies),
            why=r.why,
            convention=r.convention,
            instruction=r.instruction,
            priority=self._priority(r) or None,
            kind=SYSTEM if st.is_dealer_side else OPPONENT,
            sample_path=st.auction.then(call).path,
            rule_loc=str(r.loc) if r.loc else "",
            situation_loc=situation_loc,
        )
        self.graph.add(node)

        nxt = st.after(
            call,
            # The rule's terms, for reading; the hands that choose it, for what
            # the seat has shown (see `_chosen`).
            Constraint(promise.terms, chosen),
            agreed_trump=(r.agree.upper() or None),
            shows_suit=self._shows_suit(call, promise),
            force=(r.force or Force.NONE),
            asking=(r.asking or None),
            add_flags=frozenset(f for f in r.sets if not f.startswith("__")),
        )
        # The node's cached mask was needed only for the checks at this position,
        # which are done. Dropping it keeps a large graph's memory to its structure
        # (2.7 KB a node otherwise); it is recomputed from the terms if ever read.
        # Not for a catch-all, whose mask is the only record of the hands it
        # covers — its terms say "any".
        if not node.when.is_any():
            object.__setattr__(node.when, "_mask", None)
        object.__setattr__(node.when, "_fine", None)

        # The other side speaks next, under the same system.
        if nxt.auction.finished or self.no_recurse:
            node.children = []
        else:
            node.children = self._expand(nxt, self._dispatch(nxt))
        return node.id

    @staticmethod
    def _shows_suit(call: Call, promise: Constraint) -> str | None:
        """Does this bid naturally show its own suit?

        Read off the parsed promise rather than the source text: a rule whose
        constraint bounds the bid suit's length below at 4+ is natural. Checking
        the text would match the `H` in `hcp`.
        """
        if not isinstance(call, Bid) or call.strain == "N":
            return None
        own = Length(call.strain)
        for term in promise.terms:
            if (rng := term.bound(own)) and (rng.min or 0) >= 4:
                return call.strain
        return None

    # -- proofs -----------------------------------------------------------

    def _domain_mask(self, active: RuleSet) -> int:
        if not active.domain:
            return Constraint.any().mask()
        try:
            return self._constraint(active.domain, active.trump or None, active.loc).mask()
        except SourceError as e:
            self.error(e.message, e.loc, "", e.hint)
            return Constraint.any().mask()

    def _check_coverage(
        self,
        st: State,
        active: RuleSet,
        matched: list[tuple[CallRule, Call, Constraint]],
        reachable: int,
        u: _Universe,
    ) -> None:
        """`cover` means: no hand that can reach here is left without a call.

        A set without `cover` is allowed to leave hands out, but not silently: the
        positions where it does are tallied per set and reported beside the gap
        report, so an incomplete rule set is as visible as a missing one.
        """
        if reachable == 0:
            return
        union = 0
        for _, _, promise in matched:
            union |= u.mask(promise)
        gap = reachable & ~union
        if gap and not active.cover:
            entry = self.partial.setdefault(active.loc, [active, 0, st.auction.path, gap])
            entry[1] += 1
            return
        if gap:
            self.error(
                f"`cover` fails in {active.kind} {active.name!r}: {popcount(gap)} of "
                f"{popcount(reachable)} reachable hand classes match no call here",
                active.loc,
                st.auction.path,
                "uncovered examples: "
                + ", ".join(u.witnesses(gap))
                + "\n         add a branch for them, or widen a range",
            )

    def _check_else(
        self,
        st: State,
        matched: list[tuple[CallRule, Call, Constraint]],
        reachable_all: int,
        u: _Universe,
    ) -> None:
        """A rule marked `else` must be exactly its siblings' complement.

        `cover` goes vacuous wherever a rule set has a catch-all — `pass any`
        covers every hand, so totality is trivially true and proves nothing.
        This is the obligation that carries the weight there: the catch-all's
        own stated rule has to be precisely the hands no sibling claims, which
        is what makes `pass` on a 12-count a checkable assertion rather than a
        shrug. Reported in both directions, with witnesses.
        """
        for r, call, promise in matched:
            if not r.is_else or not r.when.strip():
                continue  # a bare `else` is the complement by construction
            mine_prio = self._priority(r)
            peers = 0  # siblings at or below this rule's priority
            betters = 0  # siblings the matcher would pick ahead of this one
            for r2, _, p2 in matched:
                if r2 is r:
                    continue
                if self._priority(r2) > mine_prio:
                    betters |= u.mask(p2)
                else:
                    peers |= u.mask(p2)
            mine = u.mask(promise) & reachable_all

            # Nothing may be left unclaimed. Overlap with a *higher*-priority
            # sibling is fine — the higher priority wins, so this rule is never
            # chosen for such a hand — so a low-priority catch-all is allowed
            # to be broad without being wrong.
            unclaimed = reachable_all & ~(mine | peers | betters)
            if unclaimed:
                self.error(
                    f"`else` on {call.segment} is too narrow: {popcount(unclaimed)} "
                    "hand class(es) match no call at all",
                    r.loc,
                    st.auction.path,
                    "unclaimed examples: "
                    + ", ".join(u.witnesses(unclaimed))
                    + "\n         widen this rule, or add a sibling that claims them",
                )

            # Overlap at equal or lower priority is ambiguous, though: the
            # matcher would fall back to file order, which is not a rule.
            ambiguous = mine & peers
            if ambiguous:
                self.error(
                    f"`else` on {call.segment} overlaps a sibling at the same "
                    f"priority on {popcount(ambiguous)} hand class(es)",
                    r.loc,
                    st.auction.path,
                    "overlapping examples: "
                    + ", ".join(u.witnesses(ambiguous))
                    + "\n         narrow this rule, or give the sibling a higher "
                    "`priority` so the matcher has a reason to prefer it",
                )

    def _check_disjoint(
        self, st: State, matched: list[tuple[CallRule, Call, Constraint]], u: _Universe
    ) -> None:
        for i, (ri, ci, pi) in enumerate(matched):
            for rj, cj, pj in matched[i + 1 :]:
                if self._priority(ri) != self._priority(rj):
                    continue  # priority settles it
                overlap = u.mask(pi) & u.mask(pj)
                if overlap == 0:
                    continue
                self.warn(
                    f"{ci.segment} and {cj.segment} both match "
                    f"{popcount(overlap)} hand class(es) at equal priority",
                    rj.loc,
                    st.auction.path,
                    f"example: {u.witnesses(overlap, 1)[0]}\n"
                    "         the matcher would break the tie by file order; "
                    "set `priority`, or narrow a range",
                )

    # -- helpers ----------------------------------------------------------

    def _pattern_to_call(self, r: CallRule, st: State) -> Call | None:
        pat = r.pattern.strip()
        low = pat.lower()
        if low in {"pass", "p"}:
            return PASS
        if low in {"x", "double"}:
            return parse_call("X")
        if low in {"xx", "redouble"}:
            return parse_call("XX")
        if pat.startswith("^"):
            return self._cheapest_in_strain(r, pat, st)
        if "{" in pat:
            self.error(
                f"unbound parameter in call pattern {pat!r}",
                r.loc,
                st.auction.path,
                "every {name} must be supplied by the block's arguments",
            )
            return None
        try:
            return parse_call(pat.upper().replace("NT", "N"))
        except ValueError:
            self.error(
                f"not a call pattern: {pat!r}",
                r.loc,
                st.auction.path,
                "write a level and strain (2H, 3NT), or pass / X / XX",
            )
            return None

    def _cheapest_in_strain(self, r: CallRule, pat: str, st: State) -> Call | None:
        """`^H` — the cheapest bid in that strain, `^^H` the one above it.

        A raise of partner's suit is one call conceptually, but its level is not
        fixed: over a 1H overcall a spade raise is 2S, over 2H it is still 2S,
        and over 2S a club raise is 3C. The level depends on the standing bid's
        *rank*, not just its level, so writing it out means either getting it
        wrong somewhere or splitting one rule set into one per level.

        Each extra caret steps one level higher, which is what distinguishes a
        simple raise from a jump.
        """
        carets = len(pat) - len(pat.lstrip("^"))
        strain = pat[carets:].strip().upper().replace("NT", "N")
        if strain not in Strain:
            self.error(
                f"not a strain in call pattern {pat!r}",
                r.loc,
                st.auction.path,
                f"write ^ followed by one of: {', '.join(Strain)}",
            )
            return None
        standing = st.auction.last_bid()
        floor = standing[0].rank if standing else -1
        steps = 0
        for level in range(1, 8):
            call = Bid(level, Strain(strain))
            if call.rank > floor:
                if steps == carets - 1:
                    return call
                steps += 1
        # Stepped off the top of the ladder: 7N is the last bid there is. Not an
        # error — the same rule set serves lower positions where the call exists.
        return None

    def _guard_holds(self, guard: str, st: State) -> bool:
        """Evaluate an `if` condition over abstract state.

        A deliberately small, fixed vocabulary: the value of guarding on state
        is that the rule stays readable, so arbitrary expressions are not
        allowed.
        """
        return all(self._clause_holds(c.strip(), st) for c in guard.split(",") if c.strip())

    def _clause_holds(self, clause: str, st: State) -> bool:
        neg = clause.startswith("!") or clause.startswith("not ")
        c = clause.removeprefix("!").removeprefix("not ").strip()
        value = self._clause_value(c, st)
        return (not value) if neg else value

    def _clause_value(self, c: str, st: State) -> bool:
        words = c.split()
        found = RULE_IF.find(words, None)
        if found is not None:
            condition, args = found
            return condition.test(st, *args)
        match words:
            case [a, "==", b]:
                return a.upper() == b.upper()
            case [a, "!=", b]:
                return a.upper() != b.upper()
            # Suit rank, C < D < H < S. Some rules turn on what a suit *outranks*,
            # not on which suit it is: a two-level new suit by opener is a
            # reverse exactly when it ranks above the suit opened.
            case [a, ("<" | ">" | "<=" | ">=") as op, b] if (
                a.upper() in Strain and b.upper() in Strain
            ):
                return compare(Strain(a.upper()).order, op + str(Strain(b.upper()).order))
        self.warn(
            f"unknown guard {c!r} — treated as false",
            None,
            st.auction.path,
            f"guards: {', '.join(if_vocabulary())}, or the forms A == B, "
            f"A != B and, comparing suit rank, A < B / A > B / A <= B / A >= B "
            f"(and each may be negated with ! or `not`)",
        )
        return False


def compile_program(program: Program) -> Graph:
    return Expander(program).run()
