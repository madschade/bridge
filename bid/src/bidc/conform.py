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

"Every hand that makes the call" is exact: the hands the seat can still hold at
the position (what its own calls and the deck allow) that pick this call over
every higher-priority sibling.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path

from . import honours
from .calls import parse_path
from .expand import Expander, Graph
from .expr import Env, parse_constraint
from .hands import shape_hcp_mask, witnesses
from .lines import Loc, SourceError
from .state import Force, State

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


def read_cases(path: Path, root: Path | None = None) -> list[Case]:
    """The cases in one `.conf` file."""
    name = str(path.relative_to(root)) if root else path.name
    cases: list[Case] = []
    for n, raw in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        line = raw.split("#", 1)[0].rstrip()
        if not line.strip():
            continue
        loc = Loc(name, n)
        if not raw[0].isspace():
            head, _, rest = line.partition(" ")
            if head != "case" or not rest.strip():
                raise SourceError(loc, "expected `case <title>`")
            cases.append(Case(rest.strip(), loc))
            continue
        if not cases:
            raise SourceError(loc, "an indented line outside any `case`")
        case = cases[-1]
        word, _, rest = line.strip().partition(" ")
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
    return cases


def load_cases(system_dir: Path) -> list[Case]:
    """Every case under `system_dir/conformance/`, in file order."""
    conf = system_dir / "conformance"
    out: list[Case] = []
    for f in sorted(conf.rglob("*.conf")) if conf.is_dir() else []:
        out.extend(read_cases(f, system_dir))
    return out


# --- compiling just enough --------------------------------------------------


@dataclass
class Position:
    """A position, compiled just far enough to judge it: the state there and
    the calls the system makes from it."""

    state: State
    children: list  # OutNode
    defs: dict


def _compile_to(program, segs: tuple[str, ...]) -> tuple[Graph, State | None, Expander]:
    """Compile the path to `segs` and the calls at its end, nothing more."""
    ex = Expander(program)
    seen: dict[str, State] = {}
    expand = ex._expand

    def spy(st, active):
        if st.depth == len(segs):
            seen["st"] = st
        return expand(st, active)

    ex._expand = spy
    if segs:
        ex.prefix = segs
        ex.budget = 0
    else:
        ex.no_recurse = True
    ex.expand_root()
    st = seen.get("st")
    if st is None and not segs:
        # The opening position is the root: no `_expand` call reaches it.
        from .state import initial

        st = initial()
    return ex.graph, st, ex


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
                self._positions[segs] = Position(st, kids, ex._defs)
        return self._positions[segs]

    # -- the expectations --

    def run(self, case: Case) -> Outcome:
        failures: list[str] = []
        for auction, trump, loc, text in case.checks:
            pos = self.position(auction)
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
            return self._check_hand(effective, words)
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

    def _check_hand(self, effective: dict, words: list[str]) -> str:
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
        bits = shape_hcp_mask((c, d, h, s), hcp)
        chosen = [seg for seg, m in effective.items() if m & bits]
        if not chosen:
            return "this hand cannot reach the position"
        return "" if chosen == [want] else f"the system bids {', '.join(chosen)}"

    def _check_force(self, auction: tuple[str, ...], call: str, what: str) -> str:
        after = self.position((*auction, call))
        if isinstance(after, str):
            return after
        side = len(auction) % 2
        force = after.state.forces[side]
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
    from .cli import read_sources

    program, _ = read_sources(system_dir)
    runner = Runner(program)
    return [runner.run(c) for c in load_cases(system_dir)]


__all__ = ["Case", "Outcome", "Runner", "load_cases", "read_cases", "run_system"]
