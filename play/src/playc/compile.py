"""Compiling a strategy: resolve the agreements it plays and what it extends,
prove it sound, emit its JSON.

The proofs run over the situation space: every combination of role, position
in the trick, contract type and opening lead that a turn can have. That space
is small, so each is checked exhaustively.

- **covered** — at every possible turn, the situations that apply reach a rule
  that always produces a card. A strategy can never be left without a card.
- **unambiguous** — two situations that apply to the same turn are not equally
  specific, so which one is consulted first is never a matter of file order.
- **reachable** — no rule follows one that always produces a card, and every
  situation is consulted at some turn.
- **honest about the future** — a strategy that sees only its own seat looks
  ahead only on deals it imagines, because playing on needs all four hands.
- **closed** — every strategy a look-ahead names exists and compiles.

Honesty about the present needs no proof: every fact is computed from the
strategy's view, and the view holds only what its visibility shows.
"""

from __future__ import annotations

import itertools
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from . import agreements, lang
from .engine import Visibility
from .facts import ATTRIBUTES, possible
from .lang import Defs, Rule, Situation, Strategy, parse_situation, parse_strategy
from .lines import Loc, SourceError, read_file

#: Bumped when the compiled JSON changes in a way a runtime must know about.
FORMAT = 2

DEFAULT_VISIBILITY = Visibility.SEAT


@dataclass(frozen=True, slots=True)
class Diagnostic:
    level: str  # "error" or "warning"
    loc: Loc | None
    message: str
    hint: str = ""

    def render(self) -> str:
        where = f"{self.loc}: " if self.loc else ""
        head = f"{where}{self.level}: {self.message}"
        return f"{head}\n  hint: {self.hint}" if self.hint else head


@dataclass(slots=True)
class Compiled:
    strategy: Strategy
    #: Every strategy a look-ahead reaches, this one included, by id.
    library: dict[str, Strategy] = field(default_factory=dict)
    diagnostics: list[Diagnostic] = field(default_factory=list)

    @property
    def errors(self) -> list[Diagnostic]:
        return [d for d in self.diagnostics if d.level == "error"]

    @property
    def warnings(self) -> list[Diagnostic]:
        return [d for d in self.diagnostics if d.level == "warning"]


# --- reading -----------------------------------------------------------------


def discover(src: Path) -> list[str]:
    """The id of every `strategies/<id>/` holding a `.play` file."""
    if not src.is_dir():
        raise SourceError(None, f"no strategies directory at {src}")
    return sorted(d.name for d in src.iterdir() if d.is_dir() and any(d.glob("*.play")))


def conventions_dir(src: Path) -> Path:
    """Where the agreements and their conventions are: `conventions/`, beside
    the strategies."""
    return src.parent / "conventions"


def check_choices(src: Path, choices: dict[str, str]) -> None:
    """Each chosen convention is one of the agreement it is chosen for."""
    root = conventions_dir(src)
    for aid, cid in choices.items():
        if aid not in agreements.discover(root):
            raise SourceError(
                None, f"no agreement {aid!r}", f"agreements: {', '.join(agreements.discover(root))}"
            )
        conventions = agreements.load(root, aid).conventions
        if cid not in conventions:
            raise SourceError(
                None, f"no convention {cid!r} of {aid}", f"conventions: {', '.join(conventions)}"
            )


def resolve(
    src: Path, sid: str, choices: dict[str, str] | None = None, chain: tuple[str, ...] = ()
) -> Strategy:
    """A strategy with everything it plays and inherits filled in.

    Each agreement it plays is settled by the convention `choices` names for
    it, or else by the agreement's default.

    A child plays its parent's agreements and its own. It sees its parent's
    `def`s and may replace them, and a replaced `def` means the new thing in the
    rules it inherits too. Its header attributes replace its parent's, and its
    `on` for the same situation replaces the parent's in place; other
    situations follow the parent's.
    """
    if sid in chain:
        raise SourceError(None, f"`extends` loops: {' -> '.join((*chain, sid))}")
    files = sorted((src / sid).glob("*.play"))
    if not files:
        raise SourceError(None, f"no strategy {sid!r}: no .play files in {src / sid}")
    forests = [read_file(f, src) for f in files]
    header = parse_strategy([[n for n in forest if n.head == "strategy"] for forest in forests])
    parent = resolve(src, header.extends, choices, (*chain, sid)) if header.extends else None

    root = conventions_dir(src)
    played = dict(parent.plays) if parent else {}
    terms = dict(parent.terms) if parent else {}
    for n in (n for forest in forests for n in forest if n.head == "plays"):
        for aid in lang.plays(n):
            if aid in played:
                raise n.error(f"{aid!r} is already played here, or by the parent")
            if aid not in agreements.discover(root):
                raise n.error(
                    f"no agreement {aid!r}",
                    f"agreements are the folders of {root}: "
                    + ", ".join(agreements.discover(root)),
                )
            agreement = agreements.load(root, aid)
            cid = (choices or {}).get(aid, agreement.default)
            played[aid] = cid
            for term, value in agreement.conventions[cid].terms.items():
                if term in terms:
                    raise n.error(f"{term!r} is a term of {aid} and of another agreement played")
                terms[term] = value

    own = parse_strategy(forests, parent.defs if parent else None, terms)
    own.plays = played
    if own.id != sid:
        raise SourceError(
            own.loc,
            f"`strategy {own.id}` sits in a directory named {sid!r}",
            "rename the directory, or change the declaration to match",
        )
    if parent is None:
        own.visibility = own.visibility or DEFAULT_VISIBILITY
        return own
    # The parent's rules mean what the child's `def`s say.
    defs = Defs(own.defs, own.terms)
    situations = [parse_situation(sit.node, defs) for sit in parent.situations]
    index = {s.key: i for i, s in enumerate(situations)}
    for sit in own.situations:
        if sit.key in index:
            situations[index[sit.key]] = sit
        else:
            situations.append(sit)
    return Strategy(
        id=own.id,
        loc=own.loc,
        name=own.name or parent.name,
        summary=own.summary or parent.summary,
        extends=own.extends,
        visibility=own.visibility or parent.visibility,
        defs=own.defs,
        plays=own.plays,
        terms=own.terms,
        situations=situations,
    )


# --- proofs ------------------------------------------------------------------


def cells() -> list[dict[str, object]]:
    """Every combination of attribute values a turn can have."""
    names = list(ATTRIBUTES)
    out = []
    for values in itertools.product(*ATTRIBUTES.values()):
        cell = dict(zip(names, values, strict=True))
        if possible(cell):
            out.append(cell)
    return out


def applies(sit: Situation, cell: dict[str, object]) -> bool:
    return all(cell[k] == v for k, v in sit.on.items())


def describe(cell: dict[str, object]) -> str:
    """A cell as the `on` clauses that name it exactly."""
    position = ("leading", "second-hand", "third-hand", "fourth-hand")[int(cell["position"]) - 1]
    if cell["opening"]:
        return f"opening-lead, {cell['denom']}"
    return f"{cell['role']}, {position}, {cell['denom']}"


def chain(strategy: Strategy, cell: dict[str, object]) -> list[Situation]:
    """The situations consulted at a turn, most specific first."""
    hits = [s for s in strategy.situations if applies(s, cell)]
    return sorted(hits, key=lambda s: -s.specificity)


def rules(strategy: Strategy) -> list[Rule]:
    return [r for sit in strategy.situations for r in sit.rules]


def check(strategy: Strategy, known: set[str] | None = None) -> list[Diagnostic]:
    """Every proof obligation. `known` is the ids a look-ahead may name."""
    out: list[Diagnostic] = []

    for rule in rules(strategy):
        ahead = rule.look_ahead
        if ahead and strategy.visibility is Visibility.SEAT and not rule.deals:
            out.append(
                Diagnostic(
                    "error",
                    rule.loc,
                    "this strategy sees only its own seat, so it cannot play on "
                    "without guessing the hands it cannot see",
                    "add `imagining <n> deals` to the rule",
                )
            )
        if ahead and known is not None and ahead.strategy not in known:
            out.append(
                Diagnostic("error", rule.loc, f"no strategy {ahead.strategy!r} to look ahead with")
            )

    for sit in strategy.situations:
        for before, after in itertools.pairwise(sit.rules):
            if before.always:
                out.append(
                    Diagnostic(
                        "error",
                        after.loc,
                        "unreachable: the rule before this one always produces a card",
                        "move it above that rule, or delete it",
                    )
                )
                break

    consulted: set[int] = set()
    ambiguous: set[tuple[int, int]] = set()
    uncovered: list[str] = []
    for cell in cells():
        situations = chain(strategy, cell)
        for a, b in itertools.combinations(situations, 2):
            pair = (id(a), id(b))
            if a.specificity == b.specificity and pair not in ambiguous:
                ambiguous.add(pair)
                out.append(
                    Diagnostic(
                        "error",
                        b.loc,
                        f"`on {b.text}` and `on {a.text}` ({a.loc}) both apply to "
                        f"{describe(cell)}, and neither is more specific",
                        f"say which comes first where they overlap: add `on {a.text}, {b.text}`",
                    )
                )
        reached = False
        for sit in situations:
            consulted.add(id(sit))
            if any(rule.always for rule in sit.rules):
                reached = True
                break
        if not reached:
            uncovered.append(describe(cell))

    if uncovered:
        out.append(
            Diagnostic(
                "error",
                strategy.loc,
                f"no rule always produces a card at {len(uncovered)} kind(s) of turn: "
                + "; ".join(uncovered),
                "end a situation that applies there with an `else`, or add `on any`",
            )
        )
    for sit in strategy.situations:
        if id(sit) not in consulted:
            out.append(
                Diagnostic(
                    "warning",
                    sit.loc,
                    f"`on {sit.text}` is never consulted: more specific situations "
                    "always produce a card first",
                )
            )
    return out


def compile_strategy(src: Path, sid: str, choices: dict[str, str] | None = None) -> Compiled:
    """Compile `sid` and every strategy its look-aheads reach, each playing the
    conventions `choices` names, by agreement, or else the defaults."""
    check_choices(src, choices or {})
    known = set(discover(src))
    library: dict[str, Strategy] = {}
    diagnostics: list[Diagnostic] = []
    todo = [sid]
    while todo:
        name = todo.pop()
        if name in library:
            continue
        strategy = resolve(src, name, choices)
        library[name] = strategy
        found = check(strategy, known)
        if name != sid and any(d.level == "error" for d in found):
            diagnostics.append(
                Diagnostic(
                    "error", None, f"{sid!r} looks ahead with {name!r}, which does not compile"
                )
            )
        elif name == sid:
            diagnostics.extend(found)
        todo.extend(
            r.look_ahead.strategy
            for r in rules(strategy)
            if r.look_ahead and r.look_ahead.strategy in known
        )
    return Compiled(library[sid], library, diagnostics)


# --- output ------------------------------------------------------------------


def body_json(strategy: Strategy) -> dict[str, Any]:
    """How one strategy plays. Situations are in the order a runtime consults
    them: most specific first. A runtime walks the ones that apply to the turn,
    and in each the rules in order, and follows the first rule that applies
    and yields a card."""
    situations = sorted(strategy.situations, key=lambda s: -s.specificity)
    return {
        "visibility": str(strategy.visibility),
        "situations": [
            {"on": sit.on, "at": str(sit.loc), "rules": [_rule_json(r) for r in sit.rules]}
            for sit in situations
        ],
    }


def to_json(compiled: Compiled) -> dict[str, Any]:
    """The compiled strategy, with every strategy its look-aheads reach."""
    s = compiled.strategy
    return {
        "format": FORMAT,
        "id": s.id,
        "name": s.name or s.id,
        "summary": s.summary,
        **({"extends": s.extends} if s.extends else {}),
        **({"agreements": s.plays} if s.plays else {}),
        **body_json(s),
        "library": {
            sid: body_json(other) for sid, other in sorted(compiled.library.items()) if sid != s.id
        },
    }


def _rule_json(rule: Rule) -> dict[str, Any]:
    out: dict[str, Any] = {"play": rule.cards}
    if rule.direction:
        out[rule.direction] = rule.measure
    if rule.when is not None:
        out["when"] = rule.when
    if rule.chance is not None:
        out["chance"] = rule.chance
    if rule.look_ahead:
        out["lookAhead"] = {"with": rule.look_ahead.strategy, "tricks": rule.look_ahead.tricks}
    if rule.deals:
        out["deals"] = rule.deals
    if rule.why:
        out["why"] = rule.why
    out["at"] = str(rule.loc)
    return out
