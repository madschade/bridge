"""Callers and tables: who calls for each of North, East, South and West.

A caller is named by its kind and a name:

    learner:a                   model `a`, being trained; seats with one name share it
    frozen:first-run/a/latest   a model's saved weights, under `model/out/runs/`, not trained
    system:sayc                 a `bidc` system
    pass                        always passes
"""

from __future__ import annotations

from dataclasses import dataclass

from bridgetypes.by_seat import BySeat
from bridgetypes.seats import Seat

KINDS = ("learner", "frozen", "system", "pass")


@dataclass(frozen=True, slots=True)
class Caller:
    kind: str
    #: The learner's name, the frozen weights' path, or the system's id; empty
    #: for `pass`.
    name: str = ""

    @classmethod
    def parse(cls, text: str) -> Caller:
        kind, _, name = text.partition(":")
        if kind not in KINDS:
            raise ValueError(f"a seat is learner:, frozen:, system: or pass, given {text!r}")
        if (kind == "pass") != (not name):
            raise ValueError(
                f"{kind} {'takes no name' if kind == 'pass' else 'needs a name'}: {text!r}"
            )
        return cls(kind, name)

    @property
    def is_model(self) -> bool:
        return self.kind in ("learner", "frozen")

    def __str__(self) -> str:
        return f"{self.kind}:{self.name}" if self.name else self.kind


@dataclass(frozen=True, slots=True)
class Table:
    """Who calls in each of the four seats, and how often the table is played."""

    callers: BySeat[Caller]
    weight: float = 1.0

    @classmethod
    def parse(cls, n: str, e: str, s: str, w: str, weight: float = 1.0) -> Table:
        return cls(
            BySeat(Caller.parse(n), Caller.parse(e), Caller.parse(s), Caller.parse(w)), weight
        )

    def caller(self, seat: Seat) -> Caller:
        return self.callers.of(seat)

    def swapped(self) -> Table:
        """The same partnerships, North-South and East-West exchanged."""
        n, e, s, w = self.callers
        return Table(BySeat(e, s, w, n), self.weight)

    def __str__(self) -> str:
        return "  ".join(f"{p}={c}" for p, c in self.callers.items())


#: Who another seat is, as a model sees it: the same as itself, another model,
#: a seat that always passes, a system it was not told of, or one of the
#: systems it was told of, numbered from `NAMED_SYSTEM`.
SAME, OTHER_MODEL, PASSER, OTHER_SYSTEM, NAMED_SYSTEM = range(5)


def identities(table: Table, seat: Seat, systems: tuple[str, ...]) -> tuple[int, int, int]:
    """Who partner, the left-hand opponent and the right-hand opponent are, as
    the caller at `seat` sees them; `systems` are the systems it knows by name."""
    me = table.caller(seat)

    def who(c: Caller) -> int:
        if c == me:
            return SAME
        if c.is_model:
            return OTHER_MODEL
        if c.kind == "pass":
            return PASSER
        return NAMED_SYSTEM + systems.index(c.name) if c.name in systems else OTHER_SYSTEM

    partner, lho, rho = (who(table.caller(s)) for s in (seat.partner, seat.lho, seat.rho))
    return partner, lho, rho
