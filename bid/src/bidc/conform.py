"""Conformance: does a compiled system say what its specification says?

Coverage (`bidc check`) asks whether every auction the system generates is
answered. It cannot see a convention the system never bids, or a position a
general rule answers where the specification has something particular to say.
Conformance asks the other question: given the agreements a system's source
document states, does the compiled graph agree with each one?

A system carries its own cases, beside its rules:

    systems/<id>/conformance/*.conf

so a new system brings its specification with it and the runner knows nothing
about any particular one. A case names an auction and states what the system
does there:

    case negative double over a one-heart overcall
      ref     booklet: competitive bidding, negative doubles
      auction 1D 1H
      X shows S 4, hcp 6+
      1S shows S 5+
      hand 4-3-3-3 9 -> X
      X forcing

The expectations:

    <call> shows <constraint>   every hand that makes the call satisfies it
                                (the constraint language of the rules)
    <call> absent | present     the system does or does not make the call here
    hand S-H-D-C <hcp> -> <call>
                                that hand class chooses that call (highest
                                priority wins, as a consumer resolves it)
    <call> forcing | game-forcing | invitational | not-forcing
                                the obligation the call leaves partner

`auction` lists the calls before the position, by space or `/`; `-` (or no
`auction` line) is the opening position. `trump <suit>` sets the trump suit a
`shows` constraint's `sp` reads. `ref` points at the source — paraphrase, never
quote. `known <reason>` marks a case as a recorded deviation: it is reported but
does not fail, and when it starts passing the runner says so, so the note can
be removed.

A system built on another runs that system's cases as its own, less those it
plays differently, each named by title and required to exist:

    include sayc
      except strong jump shifts

A case also fails where the compiler reports an error on the way to a position
it checks, or at it.

"Every hand that makes the call" is exact: the hands the seat can still hold at
the position (what its own calls and the deck allow) that pick this call over
every higher-priority sibling.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path

from bidc.core.expand import Expander, Job
from bidc.core.graph import Diagnostic, Graph
from bidc.core.hands import honours
from bidc.core.hands.masks import shape_hcp_mask, witnesses
from bidc.core.lang.errors import Loc, SourceError
from bidc.core.lang.expr import Env, parse_constraint
from bidc.core.lang.forces import Force
from bidc.core.lang.sources import read_sources
from bidc.core.state import State
from bridgetypes.auction import parse_path
from bridgetypes.by_suit import BySuit

FORCES = {
    # An ask (Stayman, Blackwood, a feature ask) obliges partner to answer: it
    # forces, whatever else it is.
    "forcing": lambda f: f in (Force.FORCING, Force.GAME_FORCING, Force.ASKING),
    "game-forcing": lambda f: f is Force.GAME_FORCING,
    "invitational": lambda f: f is Force.INVITATIONAL,
    "not-forcing": lambda f: f not in (Force.FORCING, Force.GAME_FORCING, Force.ASKING),
}


@dataclass
class Case:
    title: str
    loc: Loc
    auction: tuple[str, ...] = ()
    trump: str | None = None
    ref: str = ""
    known: str = ""
    #: (auction, trump, where, text): each check is judged at the auction and
    #: trump in force on the line above it, so one case can visit several.
    checks: list[tuple[tuple[str, ...], str | None, Loc, str]] = field(default_factory=list)


@dataclass
class Outcome:
    case: Case
    failures: list[str]

    @property
    def passed(self) -> bool:
        return not self.failures


# --- reading --------------------------------------------------------------


def _segments(text: str) -> tuple[str, ...]:
    text = text.strip()
    if text in ("", "-"):
        return ()
    path = text.replace(" ", "/").replace("NT", "N").upper()
    return tuple(c.segment for c in parse_path(path).calls)


@dataclass
class Include:
    """Another system's cases, less those named by title."""

    system: str
    loc: Loc
    #: (title, where): the cases left out, each one required to exist.
    excepts: list[tuple[str, Loc]] = field(default_factory=list)


def read_cases(path: Path, root: Path | None = None) -> list[Case]:
    """The cases in one `.conf` file. A file that includes another system's
    cases is read with `load_cases`, which knows where systems are."""
    cases, includes = _read(path, root)
    if includes:
        raise SourceError(includes[0].loc, "`include` needs the system's directory: use load_cases")
    return cases


def _read(path: Path, root: Path | None) -> tuple[list[Case], list[Include]]:
    name = str(path.relative_to(root)) if root else path.name
    cases: list[Case] = []
    includes: list[Include] = []
    current: Case | Include | None = None
    for n, raw in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        line = raw.split("#", 1)[0].rstrip()
        if not line.strip():
            continue
        loc = Loc(name, n)
        if not raw[0].isspace():
            head, _, rest = line.partition(" ")
            if head == "case" and rest.strip():
                current = Case(rest.strip(), loc)
                cases.append(current)
            elif head == "include" and len(rest.split()) == 1:
                current = Include(rest.strip(), loc)
                includes.append(current)
            else:
                raise SourceError(loc, "expected `case <title>` or `include <system>`")
            continue
        if current is None:
            raise SourceError(loc, "an indented line outside any `case`")
        word, _, rest = line.strip().partition(" ")
        rest = rest.strip()
        if isinstance(current, Include):
            if word != "except" or not rest:
                raise SourceError(loc, "expected `except <case title>` under `include`")
            current.excepts.append((rest, loc))
            continue
        case = current
        rest = rest.strip()
        if word == "auction":
            case.auction = _segments(rest)
        elif word == "trump":
            case.trump = rest.upper()
        elif word == "ref":
            case.ref = rest
        elif word == "known":
            case.known = rest or "known deviation"
        else:
            case.checks.append((case.auction, case.trump, loc, line.strip()))
    return cases, includes


def load_cases(system_dir: Path) -> list[Case]:
    """Every case under `system_dir/conformance/`, in file order, with the
    cases of each system it includes in place of the `include`."""
    return _load(system_dir, system_dir, ())


def _load(system_dir: Path, root: Path, chain: tuple[str, ...]) -> list[Case]:
    conf = system_dir / "conformance"
    out: list[Case] = []
    for f in sorted(conf.rglob("*.conf")) if conf.is_dir() else []:
        cases, includes = _read(f, root)
        out.extend(cases)
        for inc in includes:
            other = system_dir.parent / inc.system
            if inc.system == system_dir.name or inc.system in chain:
                raise SourceError(inc.loc, f"{inc.system} includes itself")
            if not (other / "conformance").is_dir():
                raise SourceError(inc.loc, f"no system {inc.system!r} with conformance cases")
            # Paths from the systems directory, so an included case says whose it is.
            included = _load(other, system_dir.parent, (*chain, system_dir.name))
            titles = {c.title for c in included}
            left_out = set()
            for title, loc in inc.excepts:
                if title not in titles:
                    raise SourceError(loc, f"{inc.system} has no case {title!r}")
                left_out.add(title)
            out.extend(c for c in included if c.title not in left_out)
    return out


# --- compiling just enough --------------------------------------------------


@dataclass
class Position:
    """A position, compiled just far enough to judge it: the state there and
    the calls the system makes from it."""

    state: State
    children: list  # OutNode
    defs: dict
    #: The errors the compiler reported on the way here and at the position.
    errors: list[Diagnostic]


def _compile_to(program, segs: tuple[str, ...]) -> tuple[Graph, State | None, Expander]:
    """Compile the path to `segs` and the calls at its end, nothing more."""
    ex = Expander(program, Job(prefix=segs, budget=0) if segs else Job(no_recurse=True))
    ex.expand_root()
    return ex.graph, ex.target, ex


def _children(graph: Graph, segs: tuple[str, ...]) -> list | None:
    level = graph.roots
    for seg in segs:
        nxt = next((i for i in level if graph.nodes[i].call.segment == seg), None)
        if nxt is None:
            return None
        level = graph.nodes[nxt].children
    return [graph.nodes[i] for i in level]


class Runner:
    def __init__(self, program) -> None:
        self.program = program
        self._positions: dict[tuple[str, ...], Position | str] = {}

    def position(self, segs: tuple[str, ...]) -> Position | str:
        """The position after `segs`, or why it does not exist."""
        if segs not in self._positions:
            graph, st, ex = _compile_to(self.program, segs)
            kids = _children(graph, segs)
            if kids is None or st is None:
                made = ()
                for seg in segs:
                    if _children(graph, (*made, seg)) is None:
                        break
                    made = (*made, seg)
                self._positions[segs] = (
                    f"the system never reaches this auction: "
                    f"{'/'.join((*made, segs[len(made)]))} is not a call it makes"
                )
            else:
                self._positions[segs] = Position(st, kids, ex.defs, graph.errors)
        return self._positions[segs]

    # -- the expectations --

    def run(self, case: Case) -> Outcome:
        failures: list[str] = []
        reported: set[tuple[str, ...]] = set()
        for auction, trump, loc, text in case.checks:
            pos = self.position(auction)
            if not isinstance(pos, str) and auction not in reported:
                reported.add(auction)
                failures += [
                    f"{loc.line}: the compiler reports at {d.path or 'the opening'}: {d.message}"
                    for d in pos.errors
                ]
            if isinstance(pos, str):
                msg = pos
            else:
                try:
                    msg = self._check(auction, trump, pos, _effective(pos), text)
                except SourceError as e:
                    msg = e.message
            if msg:
                failures.append(f"{loc.line}: {text} — {msg}")
        return Outcome(case, failures)

    def _check(
        self, auction: tuple[str, ...], trump: str | None, pos: Position, effective: dict, text: str
    ) -> str:
        words = text.split()
        if words[0] == "hand":
            return self._check_hand(pos, effective, words)
        call = _segments(words[0])[0]
        what = words[1] if len(words) > 1 else ""
        node = next((n for n in pos.children if n.call.segment == call), None)
        # Whether the system makes a call is a question about the graph, not
        # about which hands choose it.
        if what == "absent":
            return "" if node is None else "the system makes it"
        if node is None:
            return "the system does not make this call here"
        if what == "present":
            return ""
        if what == "shows":
            if not effective.get(call):
                return "no hand that can reach here chooses it"
            env = Env(defs=pos.defs, trump=trump)
            want = parse_constraint(" ".join(words[2:]), env).mask()
            stray = effective[call] & ~want
            if stray:
                eg = ", ".join(str(w) for w in witnesses(stray, 3))
                return f"also made with hands outside it, e.g. {eg}"
            return ""
        if what in FORCES:
            return self._check_force(auction, call, what)
        raise SourceError(None, f"unknown expectation {what!r}")

    def _check_hand(self, pos: Position, effective: dict, words: list[str]) -> str:
        # hand S-H-D-C <hcp> -> <call>
        try:
            arrow = words.index("->")
            s, h, d, c = (int(x) for x in words[1].split("-"))
            hcp = int(words[2])
            want = _segments(words[arrow + 1])[0]
        except (ValueError, IndexError):
            raise SourceError(None, "expected `hand S-H-D-C <hcp> -> <call>`") from None
        # Every class of that shape and HCP, whichever aces and kings make it up:
        # the case names no honours, so each of them must bid the call.
        bits = shape_hcp_mask(BySuit(c, d, h, s), hcp)
        chosen = [seg for seg, m in effective.items() if m & bits]
        if not chosen:
            if not bits & pos.state.mine.mask() & pos.state.dealable():
                return "this hand cannot reach the position"
            return "no call here takes this hand"
        return "" if chosen == [want] else f"the system bids {', '.join(chosen)}"

    def _check_force(self, auction: tuple[str, ...], call: str, what: str) -> str:
        after = self.position((*auction, call))
        if isinstance(after, str):
            return after
        side = after.state.auction.seat_of(len(auction)).side
        force = after.state.forces.of(side)
        return "" if FORCES[what](force) else f"it leaves the force {force.value}"


def _effective(pos: Position) -> dict[str, int]:
    """For each call, the hands that choose it: holdable here, inside its rule,
    and claimed by no higher-priority sibling.

    Worked out over the universe the compiler proved the position over — the
    refined one where a rule says which suit an honour is in — and returned over
    the coarse one, which is what the expectations are written against."""
    holdable = pos.state.mine.mask() & pos.state.dealable()
    local = honours.Local(holdable) if any(n.when.has_honours() for n in pos.children) else None
    if local:
        holdable = local.lift(holdable)
    ranked = sorted(pos.children, key=lambda n: -(n.priority or 0))
    out: dict[str, int] = {}
    claimed = 0
    i = 0
    while i < len(ranked):
        p = ranked[i].priority or 0
        tier = [n for n in ranked[i:] if (n.priority or 0) == p]
        masks = {
            n.call.segment: (n.when.local_mask(local) if local else n.when.mask())
            & holdable
            & ~claimed
            for n in tier
        }
        for m in masks.values():
            claimed |= m
        out.update({seg: local.project(m) if local else m for seg, m in masks.items()})
        i += len(tier)
    return out


def run_system(system_dir: Path) -> list[Outcome]:
    """Run every case a system carries."""

    program, _ = read_sources(system_dir)
    runner = Runner(program)
    return [runner.run(c) for c in load_cases(system_dir)]
