"""`Seat` and `Side`: going round the table, and the partnerships."""

from __future__ import annotations

from bridgetypes.seats import Seat, Side


def test_seats_go_clockwise_from_north():
    assert "".join(Seat) == "NESW"
    assert [s.order for s in Seat] == [0, 1, 2, 3]
    assert Seat.NORTH.after() is Seat.EAST
    assert Seat.WEST.after() is Seat.NORTH
    assert Seat.SOUTH.after(3) is Seat.EAST


def test_partner_and_opponents():
    assert Seat.NORTH.partner is Seat.SOUTH
    assert Seat.NORTH.lho is Seat.EAST
    assert Seat.NORTH.rho is Seat.WEST
    assert all(s.partner.partner is s for s in Seat)


def test_sides():
    assert Seat.EAST.side is Side.EW and Seat.SOUTH.side is Side.NS
    assert Side.NS.seats == (Seat.NORTH, Seat.SOUTH)
    assert Side.EW.other is Side.NS
    assert all(s.partner.side is s.side and s.lho.side is s.side.other for s in Seat)


def test_a_seat_is_its_letter():
    assert Seat.SOUTH == "S" and Seat("W") is Seat.WEST and repr(Seat.EAST) == "'E'"


def test_steps_to_counts_clockwise():
    assert [Seat.EAST.steps_to(s) for s in Seat] == [3, 0, 1, 2]
    assert all(s.steps_to(s.after(n)) == n for s in Seat for n in range(4))
