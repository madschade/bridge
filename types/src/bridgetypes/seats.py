"""`Seat`: North, East, South and West, and the partnerships they make (`Side`)."""

from __future__ import annotations

from .suits import Letter


class Seat(Letter):
    """A seat at the table. Members are listed clockwise from North, the order
    the calls and the cards go round."""

    NORTH = "N"
    EAST = "E"
    SOUTH = "S"
    WEST = "W"

    @property
    def order(self) -> int:
        """Place clockwise from North: North 0 to West 3."""
        return _ORDER[self]

    def after(self, step: int = 1) -> Seat:
        """The seat `step` places clockwise: the next to call or play."""
        return _SEATS[(_ORDER[self] + step) % len(_SEATS)]

    def steps_to(self, other: Seat) -> int:
        """How many places clockwise `other` sits from this seat: 0 for itself,
        1 for the left-hand opponent, 2 for partner, 3 for the right-hand."""
        return (_ORDER[other] - _ORDER[self]) % len(_SEATS)

    @property
    def lho(self) -> Seat:
        """The left-hand opponent: the next seat clockwise."""
        return self.after(1)

    @property
    def partner(self) -> Seat:
        return self.after(2)

    @property
    def rho(self) -> Seat:
        """The right-hand opponent: the seat before, clockwise."""
        return self.after(3)

    @property
    def side(self) -> Side:
        return Side.NS if self in (Seat.NORTH, Seat.SOUTH) else Side.EW


class Side(Letter):
    """A partnership."""

    NS = "NS"
    EW = "EW"

    @property
    def order(self) -> int:
        """North-South 0, East-West 1: the side of North, and of seat `order` 0."""
        return 0 if self is Side.NS else 1

    @property
    def seats(self) -> tuple[Seat, Seat]:
        return (Seat.NORTH, Seat.SOUTH) if self is Side.NS else (Seat.EAST, Seat.WEST)

    @property
    def other(self) -> Side:
        return Side.EW if self is Side.NS else Side.NS


_SEATS = tuple(Seat)
_ORDER = {s: i for i, s in enumerate(_SEATS)}
