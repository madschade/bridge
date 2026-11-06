"""Who deals a board, and who is vulnerable on it."""

from __future__ import annotations

from bridgetypes.board import dealer, vulnerability, vulnerable
from bridgetypes.seats import Seat
from bridgetypes.vulnerability import Vulnerability


def test_board_rotation():
    assert [dealer(b) for b in (1, 2, 5)] == [Seat.NORTH, Seat.EAST, Seat.NORTH]
    V = Vulnerability
    assert [vulnerability(b) for b in (1, 2, 3, 4, 17)] == [V.NONE, V.NS, V.EW, V.ALL, V.NONE]
    assert vulnerable(2, Seat.SOUTH) and not vulnerable(2, Seat.EAST)
