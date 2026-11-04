"""`BySeat` and `BySide`: a value per seat and per partnership."""

from __future__ import annotations

from bridgetypes.by_seat import BySeat
from bridgetypes.by_side import BySide
from bridgetypes.seats import Seat, Side


def test_a_value_per_seat_north_first():
    v = BySeat("n", "e", "s", "w")
    assert v.of(Seat.SOUTH) == "s" and v.west == "w"
    assert v.replace(Seat.EAST, "E") == ("n", "E", "s", "w")
    assert [s for s, _ in v.items()] == list(Seat)


def test_a_value_per_side():
    v = BySide(1, 2)
    assert v.of(Side.NS) == 1 and v.of(Seat.EAST.side) == 2
    assert v.replace(Side.EW, 5) == (1, 5) and v.replace(Side.NS, 0) == (0, 2)
