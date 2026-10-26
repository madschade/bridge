"""Seats and tables: who calls for each of North, East, South and West.

A seat is named by its kind and a name:

    learner:a                   model `a`, being trained; seats with one name share it
    frozen:first-run/a/latest   a model's saved weights, under `model/out/runs/`, not trained
    system:sayc                 a `bidc` system
    pass                        always passes
"""

from __future__ import annotations

from dataclasses import dataclass

POSITIONS = "NESW"
KINDS = ("learner", "frozen", "system", "pass")


@dataclass(frozen=True, slots=True)
class Seat:
    kind: str
    #: The learner's name, the frozen weights' path, or the system's id; empty
    #: for `pass`.
    name: str = ""

    @classmethod
    def parse(cls, text: str) -> Seat:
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
    """The four seats, North first, and how often the table is played."""

    seats: tuple[Seat, Seat, Seat, Seat]
    weight: float = 1.0

    @classmethod
    def parse(cls, n: str, e: str, s: str, w: str, weight: float = 1.0) -> Table:
        return cls((Seat.parse(n), Seat.parse(e), Seat.parse(s), Seat.parse(w)), weight)

    def seat(self, position: str) -> Seat:
        return self.seats[POSITIONS.index(position)]

    def swapped(self) -> Table:
        """The same partnerships, North-South and East-West exchanged."""
        n, e, s, w = self.seats
        return Table((e, s, w, n), self.weight)

    def __str__(self) -> str:
        return "  ".join(f"{p}={s}" for p, s in zip(POSITIONS, self.seats, strict=True))


#: Who another seat is, as a model sees it: the same as itself, another model,
#: a seat that always passes, a system it was not told of, or one of the
#: systems it was told of, numbered from `NAMED_SYSTEM`.
SAME, OTHER_MODEL, PASSER, OTHER_SYSTEM, NAMED_SYSTEM = range(5)


def identities(table: Table, position: str, systems: tuple[str, ...]) -> tuple[int, int, int]:
    """Who partner, the left-hand opponent and the right-hand opponent are, as
    the seat at `position` sees them; `systems` are the systems it knows by name."""
    me = table.seat(position)
    i = POSITIONS.index(position)

    def who(seat: Seat) -> int:
        if seat == me:
            return SAME
        if seat.is_model:
            return OTHER_MODEL
        if seat.kind == "pass":
            return PASSER
        return NAMED_SYSTEM + systems.index(seat.name) if seat.name in systems else OTHER_SYSTEM

    return tuple(who(table.seats[(i + k) % 4]) for k in (2, 1, 3))  # type: ignore[return-value]
