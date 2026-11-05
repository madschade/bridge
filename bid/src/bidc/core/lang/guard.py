"""`Guard`: the situation an `on` set describes, `responder, partner-opened
1NT, uncontested`, as its comma-separated clauses. A guard's specificity is its
clause count: where two guards hold, the more specific one applies."""

from __future__ import annotations

from dataclasses import dataclass

from .errors import Loc, SourceError


@dataclass(frozen=True, slots=True)
class Guard:
    """A parsed situation guard: a conjunction of clauses."""

    clauses: tuple[str, ...]
    loc: Loc | None = None

    @property
    def specificity(self) -> int:
        return len(self.clauses)

    def __str__(self) -> str:
        return ", ".join(self.clauses)


def parse_guard(text: str, loc: Loc | None = None) -> Guard:
    clauses = tuple(c.strip() for c in text.split(",") if c.strip())
    if not clauses:
        raise SourceError(loc, "`on` needs at least one condition")
    return Guard(clauses, loc)


@dataclass(frozen=True, slots=True)
class Clause:
    """One clause of a rule's `if`: its words, and whether `not` negates it."""

    words: tuple[str, ...]
    negated: bool = False


def parse_if(text: str) -> tuple[Clause, ...]:
    """A rule's `if`: comma-separated clauses, all of which must hold."""
    out = []
    for raw in text.split(","):
        clause = raw.strip()
        if not clause:
            continue
        negated = clause.startswith("not ")
        words = clause.removeprefix("not ").split()
        out.append(Clause(tuple(words), negated))
    return tuple(out)
