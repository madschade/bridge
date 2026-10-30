"""The seats, sides, denominations, doubling and vulnerability a score depends on."""

from __future__ import annotations

from enum import IntEnum, StrEnum


class Seat(StrEnum):
    N = "N"
    E = "E"
    S = "S"
    W = "W"

    @property
    def side(self) -> Side:
        return Side.NS if self in (Seat.N, Seat.S) else Side.EW

    def left(self, steps: int = 1) -> Seat:
        """The seat `steps` places to the left: the next to deal or call."""
        return SEATS[(SEATS.index(self) + steps) % 4]


SEATS = tuple(Seat)


class Side(StrEnum):
    NS = "NS"
    EW = "EW"


class Denom(StrEnum):
    CLUBS = "C"
    DIAMONDS = "D"
    HEARTS = "H"
    SPADES = "S"
    NOTRUMP = "N"

    @property
    def per_trick(self) -> int:
        return 20 if self in (Denom.CLUBS, Denom.DIAMONDS) else 30


class Doubled(IntEnum):
    UNDOUBLED = 0
    DOUBLED = 1
    REDOUBLED = 2


class Vulnerability(StrEnum):
    NONE = "-"
    NS = "NS"
    EW = "EW"
    ALL = "all"

    def covers(self, seat: Seat) -> bool:
        return self is Vulnerability.ALL or self.value == seat.side.value
