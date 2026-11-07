"""`Expander`: compile a `Program` into a `Graph`.

The walk starts at the opening position. At each position it finds the
situation the position is in (`dispatch.py`), the rules of that situation's
rule set whose `if` holds and whose call is legal there, and the hands each one needs. It
checks them (`proofs.py`), makes a node for each call some hand chooses, and
walks on from the position after each. Positions with equal sharing keys are
compiled once. The walk ends where the auction does, at a gap, or at
`max-depth`; what it noted on the way is reported at the end (`records.py`).

A `Job` limits the walk to one part of the graph, for `parallel.py`.
"""

from __future__ import annotations

from dataclasses import dataclass, replace

from bidc.core.hands.constraints.constraint import Constraint
from bidc.core.hands.honours import Local
from bidc.core.hands.masks import bounds, hcp_ceiling_mask, min_hcp
from bidc.core.hands.metrics import Length
from bidc.core.hands.models import Bounds
from bidc.core.lang.call_rule import CallRule
from bidc.core.lang.errors import Loc, SourceError
from bidc.core.lang.expr import Env, parse_constraint
from bidc.core.lang.forces import Force
from bidc.core.lang.invocation import Invocation
from bidc.core.lang.program import Program
from bidc.core.lang.rule_set import RuleSet
from bridgetypes.calls import Bid, Call
from bridgetypes.deck import DECK_HCP
from bridgetypes.suits import Strain

from .conditions import compare
from .dispatch import Dispatcher
from .graph import Diagnostic, Graph, Level, OutNode, Speaker, node_id, position_id
from .matcher import Matcher
from .proofs import Match, check_else, check_overlap, cover_failure, uncovered
from .records import Gap, Records
from .state import State, initial
from .universe import COARSE, Universe


@dataclass(frozen=True, slots=True)
class Job:
    """Which part of the graph to compile.

    `prefix` is an auction: the walk follows it one call at a time, compiling
    neither the other calls nor the checks on the way, and compiles everything
    below where it leads. Past `budget` nodes, positions not yet started are
    left for jobs of their own (`Expander.delegated`). `no_recurse` compiles the
    openings and nothing below them.
    """

    prefix: tuple[str, ...] = ()
    budget: int | None = None
    no_recurse: bool = False


@dataclass(frozen=True, slots=True)
class _Chosen:
    """A call some hand chooses at a position, and the hands that do, over the
    coarse universe."""

    match: Match
    hands: int


class Expander:
    """Compiles a program, or the part of it a `Job` names."""

    def __init__(self, program: Program, job: Job | None = None) -> None:
        self.p = program
        self.job = job or Job()
        self.graph = Graph()
        self.records = Records()
        #: Positions this job left for jobs of their own.
        self.delegated: list[str] = []
        #: The position the job's prefix leads to, once the walk reaches it.
        self.target: State | None = None
        self._memo: dict[tuple, list[str]] = {}
        self._constraints: dict[tuple[str, str | None, Bounds | None], Constraint] = {}
        self._seen: set[tuple[Level, str, Loc | None]] = set()
        self._dispatcher = Dispatcher(program, self.report)
        self.defs = self._resolve_defs()

    # -- setup ------------------------------------------------------------

    def _resolve_defs(self) -> dict[str, Constraint]:
        """Each `def`, parsed. One may use another, in any order."""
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
                # Parse one again to raise its own error: an unknown name, or a cycle.
                name, d = next(iter(pending.items()))
                parse_constraint(d.body, Env(defs=out), d.loc)
                raise SourceError(d.loc, f"`def` cycle involving {name!r}")
        return out

    def _constraint(
        self, src: str, trump: str | None, loc: Loc | None, st: State | None = None
    ) -> Constraint:
        """A rule's constraint, parsed once per text and trump. A `team-` metric
        reads what partner can hold at `st`, so partner's bounds join the key
        for a constraint that uses one."""
        partner = self._partner_bounds(st) if st is not None and "team" in src else None
        key = (src, trump, partner)
        hit = self._constraints.get(key)
        if hit is None:
            env = Env(defs=self.defs, trump=trump, partner=partner)
            hit = parse_constraint(src, env, loc)
            self._constraints[key] = hit
        return hit

    @staticmethod
    def _partner_bounds(st: State) -> Bounds:
        """What partner can hold: what partner's calls have shown, capped by the
        deck, 40 HCP less the least the other three seats have shown. The
        sharing key holds all four seats' shown hands, so positions sharing a
        key have the same bounds."""
        others = sum(min_hcp(c.mask()) for s, c in st.shown.items() if s is not st.partner_seat)
        mask = st.partners.mask() & hcp_ceiling_mask(max(0, DECK_HCP - others))
        return bounds(mask or st.partners.mask())

    # -- diagnostics ------------------------------------------------------

    def report(self, d: Diagnostic) -> None:
        """Add a diagnostic, once per level, message and location: a shared
        subtree would otherwise repeat it at every auction reaching it."""
        key = (d.level, d.message, d.loc)
        if key not in self._seen:
            self._seen.add(key)
            self.graph.diagnostics.append(d)

    def error(self, msg: str, loc: Loc | None = None, path: str = "", hint: str = "") -> None:
        self.report(Diagnostic(Level.ERROR, msg, loc, path, hint))

    def warn(self, msg: str, loc: Loc | None = None, path: str = "", hint: str = "") -> None:
        self.report(Diagnostic(Level.WARNING, msg, loc, path, hint))

    def _source_error(self, e: SourceError, path: str) -> None:
        self.error(e.message, e.loc, path, e.hint)

    # -- entry ------------------------------------------------------------

    def run(self) -> Graph:
        self.expand_root()
        return self.finish()

    def expand_root(self) -> list[str]:
        """Compile from the opening position, without the end-of-run reports."""
        if self.p.root is None:
            raise SourceError(None, "no `open` declaration: nothing to compile")
        st = initial()
        if not self.job.prefix:
            self.target = st
        self.graph.roots = self._expand_seat(st, self.p.root)
        return self.graph.roots

    def finish(self) -> Graph:
        """Add the end-of-run reports."""
        for d in self.records.report(self.p.max_depth):
            self.report(d)
        return self.graph

    # -- the walk ---------------------------------------------------------

    def _expand(self, st: State, active: RuleSet | None) -> list[str]:
        """The ids of the calls at `st`, compiling them unless a position with
        the same sharing key already has."""
        prefix = self.job.prefix
        if st.depth == len(prefix):
            self.target = st
        if st.auction.finished or st.auction.only_passes:
            # Passes only: nobody has opened, so this is the opening position,
            # compiled at the root.
            return []
        if st.depth >= self.p.max_depth:
            self.records.depth_capped.append(st.auction.path)
            return []

        if st.depth < len(prefix):
            # On the prefix: only its call is compiled here, so the result is
            # not shared.
            return self._expand_seat(st, active)
        if (
            self.job.budget is not None
            and st.depth > len(prefix)
            and len(self.graph.nodes) >= self.job.budget
        ):
            # Left for a job of its own, and not remembered, so nothing here
            # shares the empty result.
            self.delegated.append(st.auction.path)
            return []

        key = (st.key(), (active.name, active.domain, active.trump) if active else None)
        hit = self._memo.get(key)
        if hit is not None:
            self.graph.reused += 1
            if not hit:
                self._record_gap(st)
            return hit
        # Reserved before recursing, so an auction that comes back to this
        # position shares it instead of recursing forever.
        self._memo[key] = []

        ids = self._expand_seat(st, active)
        self._memo[key] = ids
        if not ids:
            self._record_gap(st)
        return ids

    def _record_gap(self, st: State) -> None:
        """Note a position the auction can reach where no call is compiled. No
        node is made: the auction stops there. Not a gap if the auction is over,
        or if no hand the seat could hold reaches it."""
        if st.auction.finished:
            return
        if not (st.mine.mask() & st.dealable()):
            return
        pos = position_id(st)
        if self.records.has_gap(pos):
            return
        bits = [st.role.value]
        if st.contested:
            bits.append("contested")
        if st.force in (Force.FORCING, Force.GAME_FORCING):
            bits.append("after a forcing call")
        elif st.force is Force.INVITATIONAL:
            bits.append("after an invitation")
        if st.has_fit:
            bits.append("with a fit")
        bits.append(f"turn {_our_turn(st)}")
        self.records.gap(Gap(", ".join(bits), st.auction.path, pos))

    def _expand_seat(self, st: State, active: RuleSet | None) -> list[str]:
        """Compile the calls at `st` under `active`, the rule set of the
        situation it is in: None if no situation describes it."""
        if active is None:
            return []

        legal = {c.segment for c in st.auction.legal_calls()}
        dealable = st.dealable()
        # The hands this seat can hold: what its calls allow, within what the
        # deck leaves it.
        holdable = st.mine.mask() & dealable
        matches: list[Match] = []
        catchall: Match | None = None
        for r in self._splice(active):
            m = self._match(r, st, legal, holdable, matches)
            if m is None:
                continue
            if r.is_else and not r.when.strip():
                # A bare `else` takes the hands its siblings leave, worked out
                # once they are all known.
                catchall = m
            else:
                matches.append(m)

        refined = any(m.promise.has_honours() for m in matches)
        u = Universe(Local(holdable)) if refined else COARSE
        holdable = u.lift(holdable)
        reachable = u.lift(dealable & self._domain_mask(active))

        if catchall is not None:
            claimed = 0
            for m in matches:
                claimed |= u.mask(m.promise)
            gap = reachable & ~claimed
            r = catchall.rule
            self.records.else_seen(r, catchall.call, st.auction.path, needed=gap != 0)
            # Where no hand is left, no node: it would be a call nobody makes.
            if gap != 0:
                matches.append(replace(catchall, promise=u.catchall(gap)))

        on_prefix = st.depth < len(self.job.prefix)
        if not on_prefix:
            self._check(st, active, matches, reachable, u)

        chosen = self._chosen(st, matches, holdable, u)

        if on_prefix:
            # Only the prefix call. Filtered here, after every sibling has
            # counted towards what the catch-all takes, so the prefix call's
            # hands and id are those of the full compile.
            chosen = [c for c in chosen if c.match.call.segment == self.job.prefix[st.depth]]

        where = str(active.loc) if active.loc else ""
        return [self._emit(st, c, where) for c in chosen]

    def _match(
        self, r: CallRule, st: State, legal: set[str], holdable: int, matches: list[Match]
    ) -> Match | None:
        """`r` at `st`, if it applies: its `if` holds, its call is legal, no
        earlier rule has the call, and some hand the seat can hold fits it."""
        path = st.auction.path
        try:
            if r.guard and not self._if_holds(r, st):
                return None
        except SourceError as e:
            self._source_error(e, path)
            return None
        try:
            pattern = r.call_pattern()
        except SourceError as e:
            self._source_error(e, path)
            return None
        call = pattern.at(st.auction)
        if call is None or call.segment not in legal:
            return None
        clash = next((m.rule for m in matches if m.call.segment == call.segment), None)
        if clash is not None:
            self.warn(
                f"{call.segment} already has a rule in this situation; this one is discarded",
                r.loc,
                path,
                f"the surviving rule is at {clash.loc}. A call means one thing "
                "per situation: combine them with `|` instead of writing two "
                "rules.",
            )
            return None

        try:
            promise = self._constraint(r.when, r.trump or st.agreed_trump, r.loc, st)
        except SourceError as e:
            self._source_error(e, path)
            return None
        if r.is_else and not r.when.strip():
            return Match(r, call, promise, self._priority(r))
        if not promise.satisfiable():
            if "team" in r.when:
                # A partnership total partner's calls already settle: the rule
                # does not apply here.
                return None
            self.error(
                f"{call.segment} has a rule no hand can satisfy",
                r.loc,
                path,
                f"the rule reads: {promise}",
            )
            return None
        if not st.mine.conjoin(promise).satisfiable() or not (promise.mask() & holdable):
            # No hand this seat can hold fits it, by its own calls or by the
            # deck. No node; `cover` reports any hands this leaves without a
            # call.
            return None
        return Match(r, call, promise, self._priority(r))

    def _priority(self, r: CallRule) -> int:
        try:
            return r.priority_value()
        except SourceError as e:
            self._source_error(e, "")
            return 0

    def _check(
        self, st: State, active: RuleSet, matches: list[Match], reachable: int, u: Universe
    ) -> None:
        path = st.auction.path
        gap = uncovered(matches, reachable, u) if reachable else 0
        if gap and not active.cover:
            self.records.left_hands(active, path, gap)
        elif gap:
            self.report(cover_failure(active, gap, reachable, u, path))
        for d in check_else(matches, reachable, u, path):
            self.report(d)
        for d in check_overlap(matches, u, path):
            self.report(d)

    def _chosen(self, st: State, matches: list[Match], holdable: int, u: Universe) -> list[_Chosen]:
        """Each call with the hands that choose it: its rule's, less those a
        higher-priority call takes. A call no hand chooses is left out, and
        noted: a rule never chosen anywhere is reported at the end."""
        masks = [u.mask(m.promise) for m in matches]
        out = []
        for i, m in enumerate(matches):
            taken = 0
            for j, other in enumerate(matches):
                if other.priority > m.priority:
                    taken |= masks[j]
            hands = masks[i] & ~taken
            if hands & holdable:
                out.append(_Chosen(m, u.project(hands)))
                self.records.chosen(m.rule, m.call, st.auction.path)
            else:
                by = [
                    other.call.segment
                    for j, other in enumerate(matches)
                    if other.priority > m.priority and masks[j] & masks[i] & holdable
                ]
                self.records.unchosen(m.rule, m.call, st.auction.path, by)
        return out

    def _emit(self, st: State, chosen: _Chosen, situation_loc: str) -> str:
        """Make the node for one call, and compile the position after it."""
        m = chosen.match
        r, call, promise = m.rule, m.call, m.promise
        node = OutNode(
            id=node_id(st, call),
            call=call,
            when=promise,
            display=r.alias or call.display,
            promises=list(r.shows),
            denies=list(r.denies),
            why=r.why,
            convention=r.convention,
            instruction=r.instruction,
            priority=m.priority or None,
            kind=Speaker.SYSTEM if st.is_dealer_side else Speaker.OPPONENT,
            sample_path=st.auction.then(call).path,
            rule_loc=str(r.loc) if r.loc else "",
            situation_loc=situation_loc,
        )
        self.graph.add(node)

        nxt = st.after(
            call,
            # The rule's terms, to read; the hands that choose it, for what the
            # seat has shown.
            Constraint(promise.terms, chosen.hands),
            agreed_trump=(r.agree.upper() or None),
            shows_suit=_shows_suit(call, promise),
            force=(r.force or Force.NONE),
            asking=(r.asking or None),
            add_flags=frozenset(r.sets),
            tag=r.convention if r.convention in self._dispatcher.read_tags else "",
        )
        # The checks at this position are done; the node keeps its terms.
        node.when.drop_masks()

        if nxt.auction.finished or self.job.no_recurse:
            node.children = []
        else:
            node.children = self._expand(nxt, self._dispatcher.dispatch(nxt))
        return node.id

    # -- rule sets --------------------------------------------------------

    def _resolve(self, inv: Invocation) -> RuleSet:
        return self.p.lookup(inv.name, inv.loc).bind_invocation(inv)

    def _splice(self, rs: RuleSet, seen: tuple[str, ...] = ()) -> list[CallRule]:
        """The rules of `rs`, with each `use` replaced by the used set's rules.
        A used set's rules take its `domain`, conjoined into their constraints,
        and its trump."""
        out: list[CallRule] = []
        for r in rs.rules:
            if isinstance(r, CallRule):
                out.append(_contextualise(r, rs.trump, ""))
                continue
            inv = r.invocation
            if inv.name in seen:
                self.error(f"`use` cycle: {' -> '.join((*seen, inv.name))}", inv.loc)
                continue
            sub = self._resolve(inv)
            for child in self._splice(sub, (*seen, inv.name)):
                out.append(_contextualise(child, sub.trump or rs.trump, sub.domain))
        return out

    def _domain_mask(self, active: RuleSet) -> int:
        if not active.domain:
            return Constraint.any().mask()
        try:
            return self._constraint(active.domain, active.trump or None, active.loc).mask()
        except SourceError as e:
            self._source_error(e, "")
            return Constraint.any().mask()

    # -- `if` -------------------------------------------------------------

    def _if_holds(self, r: CallRule, st: State) -> bool:
        """Does every clause of `r`'s `if` hold at `st`? A clause is a situation
        condition that binds nothing, or a comparison of two words."""
        matcher = Matcher(st)
        for clause in r.conditions():
            value = _compared(clause.words)
            if value is None:
                value = matcher.holds(clause.words, r.loc)
            if value is clause.negated:
                return False
        return True


def _compared(words: tuple[str, ...]) -> bool | None:
    """A comparison of two words, after binding: `{M} != H` is `S != H`. Or of
    two suits' rank, C < D < H < S: a new suit at the two level is a reverse when
    it ranks above the suit opened. None if `words` are not a comparison."""
    match words:
        case (a, "==", b):
            return a.upper() == b.upper()
        case (a, "!=", b):
            return a.upper() != b.upper()
        case (a, ("<" | ">" | "<=" | ">=") as op, b) if a.upper() in Strain and b.upper() in Strain:
            return compare(Strain(a.upper()).order, op + str(Strain(b.upper()).order))
    return None


def _contextualise(r: CallRule, trump: str, domain: str) -> CallRule:
    """`r` with an enclosing set's trump and domain."""
    if not trump and not domain:
        return r
    when = r.when
    if domain:
        when = f"({domain}), ({when})" if when.strip() else domain
    return replace(r, when=when, trump=trump or r.trump)


def _our_turn(st: State) -> int:
    """Which of this seat's turns this is: 1 for its first call."""
    return sum(1 for i in range(len(st.auction.calls)) if st.auction.seat_of(i) is st.seat) + 1


def _shows_suit(call: Call, promise: Constraint) -> str | None:
    """The suit a bid shows naturally: its own, if its constraint needs 4+
    cards there."""
    if not isinstance(call, Bid) or call.strain is Strain.NOTRUMP:
        return None
    own = Length(call.strain)
    for term in promise.terms:
        if (rng := term.bound(own)) and (rng.min or 0) >= 4:
            return call.strain
    return None


def compile_program(program: Program) -> Graph:
    return Expander(program).run()
