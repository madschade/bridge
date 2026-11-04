"""`on` guards, and the classes of call a guard can name.

A guard is a comma-separated conjunction of clauses. Clauses are matched in
order and may bind a variable (`as M`), so a later clause can refer to an
earlier binding — `other-major as X` needs a major already bound. A guard's
specificity is its clause count.
"""

from __future__ import annotations

from dataclasses import dataclass

from bridgetypes.calls import Bid, Call

from .lines import Loc, SourceError

MAJORS = ("H", "S")
MINORS = ("C", "D")


# --- call classes ---------------------------------------------------------


def is_class(call: Call, name: str) -> bool:
    """Does `call` belong to the named class of bids?"""
    if name == "any":
        return True
    if not isinstance(call, Bid):
        return False
    level, strain = call.level, call.strain
    match name:
        case "1-major":
            return level == 1 and strain in MAJORS
        case "1-minor":
            return level == 1 and strain in MINORS
        case "1-suit":
            return level == 1 and strain != "N"
        case "1NT" | "1N":
            return level == 1 and strain == "N"
        case "2NT" | "2N":
            return level == 2 and strain == "N"
        case "3NT" | "3N":
            return level == 3 and strain == "N"
        case "4NT" | "4N":
            return level == 4 and strain == "N"
        case "2C":
            return level == 2 and strain == "C"
        case "weak-two":
            return level == 2 and strain in ("D", "H", "S")
        case "preempt":
            return level >= 3 and strain != "N"
        case "major":
            return strain in MAJORS
        case "minor":
            return strain in MINORS
        case "suit":
            return strain != "N"
        case "notrump":
            return strain == "N"
    return False


CALL_CLASSES = frozenset(
    {
        "any",
        "1-major",
        "1-minor",
        "1-suit",
        "1NT",
        "1N",
        "2NT",
        "2N",
        "3NT",
        "3N",
        "4NT",
        "4N",
        "2C",
        "weak-two",
        "preempt",
        "major",
        "minor",
        "suit",
        "notrump",
    }
)


# --- guards --------------------------------------------------------------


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
