"""`Dispatcher`: which `on` situation a position is in.

Of the situations whose guard holds (`matcher.py`), the one with the most
clauses applies. A `fallback` situation applies only where no other does. Two
that tie are an error. The rule set it gives is bound to what the guard
captured (`as M`).

A `partial` situation leaves the hands it gives no call to the `fallback`
situation that matches the same position, if one does: `Active.falls_to`.
"""

from __future__ import annotations

import difflib
from collections.abc import Callable
from dataclasses import dataclass

from bidc.core.lang.call_rule import CallRule
from bidc.core.lang.errors import Loc, SourceError
from bidc.core.lang.guard import Guard, parse_guard
from bidc.core.lang.program import Program
from bidc.core.lang.roles import ROLES, Role
from bidc.core.lang.rule_set import RuleSet, RuleSetKind

from .conditions import tags_in
from .graph import Diagnostic, Level
from .matcher import Matcher, Test, compile_guard
from .state import State


@dataclass(frozen=True, slots=True)
class Situation:
    """An `on` set, its parsed guard, and the guard's clauses resolved."""

    guard: Guard
    rule_set: RuleSet
    tests: tuple[Test, ...]


@dataclass(frozen=True, slots=True)
class Active:
    """The bound rule set of the situation a position is in, and, when that
    situation is `partial`, the bound rule set of the fallback its other hands
    fall to."""

    rules: RuleSet
    falls_to: RuleSet | None = None


@dataclass(frozen=True, slots=True)
class _Found:
    """A situation whose guard holds, and what the guard captured."""

    situation: Situation
    bindings: dict[str, str]


class Dispatcher:
    """Finds the situation each position is in. Problems go to `report`."""

    def __init__(self, program: Program, report: Callable[[Diagnostic], None]) -> None:
        self._report = report
        #: Every situation, most specific first.
        self._situations = sorted(
            (_situation(rs) for rs in program.situations),
            key=lambda s: -s.guard.specificity,
        )
        self._candidates: dict[tuple[Role, str | None], list[Situation]] = {}
        #: The tags any guard or `if` names. Only these are recorded in the
        #: state, so a tag nothing reads cannot keep two positions apart.
        self.read_tags = _read_tags(program, report)

    def dispatch(self, st: State) -> Active | None:
        """The situation `st` is in, or None if none describes it."""
        specific = self._one(st, self._best(st, fallback=False))
        general = None
        if specific is None or specific.partial:
            general = self._one(st, self._best(st, fallback=True))
        if specific is None:
            return Active(general) if general is not None else None
        return Active(specific, general)

    def _one(self, st: State, best: list[_Found]) -> RuleSet | None:
        """The bound rule set of the first of `best`; two or more are reported."""
        if not best:
            return None
        if len(best) > 1:
            names = " / ".join(str(f.situation.guard) for f in best)
            self._report(
                Diagnostic(
                    Level.ERROR,
                    "two situations match this position equally specifically",
                    best[1].situation.rule_set.loc,
                    st.auction.path,
                    f"ambiguous between: {names}\n"
                    "         add a condition to one so the compiler has a reason "
                    "to prefer it",
                )
            )
        return best[0].situation.rule_set.bind_situation(best[0].bindings)

    def _best(self, st: State, *, fallback: bool) -> list[_Found]:
        """The most specific situations of one kind whose guards hold: all of
        them, if tied."""
        best: list[_Found] = []
        best_spec = -1
        matcher = Matcher(st)
        for s in self._for(st.role, st.asking):
            if s.rule_set.fallback is not fallback:
                continue
            if s.guard.specificity < best_spec:
                break
            try:
                bindings = matcher.match(s.tests)
            except SourceError as e:
                self._report(
                    Diagnostic(
                        Level.ERROR, e.message, e.loc or s.rule_set.loc, st.auction.path, e.hint
                    )
                )
                continue
            if bindings is None:
                continue
            if s.guard.specificity > best_spec:
                best_spec, best = s.guard.specificity, [_Found(s, bindings)]
            else:
                best.append(_Found(s, bindings))
        return best

    def _for(self, role: Role, asking: str | None) -> list[Situation]:
        """The situations whose guards can hold for this role and this answer
        awaited, most specific first. A guard naming a role holds only for that
        role, and one naming `asking <name>` only while that answer is awaited;
        skipping the others leaves the match unchanged."""
        key = (role, asking)
        hit = self._candidates.get(key)
        if hit is None:
            hit = []
            for s in self._situations:
                clauses = s.guard.clauses
                needs_role = {ROLES[c] for c in clauses if c in ROLES}
                if needs_role and needs_role != {role}:
                    continue
                needs = [c.split()[1] for c in clauses if c.startswith("asking ")]
                if any(n != asking for n in needs):
                    continue
                if "asking" in clauses and asking is None:
                    continue
                hit.append(s)
            self._candidates[key] = hit
        return hit


def _read_tags(program: Program, report: Callable[[Diagnostic], None]) -> frozenset[str]:
    """The tags the program's guards and `if`s name. One that no rule carries
    is an error: the guard could never hold."""
    sets = [*program.blocks.values(), *program.situations]
    if program.root is not None:
        sets.append(program.root)
    declared: set[str] = set()
    named: dict[str, Loc] = {}
    for rs in sets:
        if rs.kind is RuleSetKind.ON:
            for tag in tags_in(rs.guard.replace(",", " ").split()):
                named.setdefault(tag, rs.loc)
        for r in rs.rules:
            if not isinstance(r, CallRule):
                continue
            declared.add(r.convention)
            for tag in tags_in(r.guard.replace(",", " ").split()):
                named.setdefault(tag, r.loc)
    for tag, loc in named.items():
        if tag in declared:
            continue
        near = difflib.get_close_matches(tag, [d for d in declared if d], n=1, cutoff=0.6)
        report(
            Diagnostic(
                Level.ERROR,
                f"no rule is tagged @{tag}",
                loc,
                "",
                f"did you mean @{near[0]}?" if near else f"tag the rule it means: `... @{tag}`",
            )
        )
    return frozenset(named)


def _situation(rs: RuleSet) -> Situation:
    guard = parse_guard(rs.guard, rs.loc)
    return Situation(guard, rs, compile_guard(guard))
