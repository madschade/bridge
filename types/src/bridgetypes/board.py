"""Boards: who deals a duplicate board and who is vulnerable on it.

`dealer(1)` is North and `vulnerability(1)` none; `dealer(2)` is East and
`vulnerability(2)` North-South. Both repeat every 16 boards.
"""

from __future__ import annotations

from .seats import Seat
from .vulnerability import Vulnerability

_V = Vulnerability
_VUL = (
    _V.NONE, _V.NS, _V.EW, _V.ALL, _V.NS, _V.EW, _V.ALL, _V.NONE,
    _V.EW, _V.ALL, _V.NONE, _V.NS, _V.ALL, _V.NONE, _V.NS, _V.EW,
)  # fmt: skip


def dealer(board: int) -> Seat:
    """Board 1 is dealt by North, board 2 by East, and so on round the table."""
    return Seat.NORTH.after(board - 1)


def vulnerability(board: int) -> Vulnerability:
    return _VUL[(board - 1) % 16]


def vulnerable(board: int, seat: Seat) -> bool:
    return vulnerability(board).covers(seat)
