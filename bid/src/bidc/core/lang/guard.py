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
