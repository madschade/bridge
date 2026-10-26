"""An auction kept call by call: which calls are legal, and whether it is over.

These are the laws of bridge as `bidc` states them, held as a few numbers so
that thousands of auctions can be stepped side by side.
"""

from __future__ import annotations

import numpy as np

from .encode import CALL_ID, CALLS

#: Index in `CALLS` of the first bid, 1C; pass, double and redouble come before.
FIRST_BID = 3


class AuctionState:
    """The calls so far, from the dealer, and what they leave standing."""

    __slots__ = ("calls", "doubled", "last_bid", "last_bidder", "passes")

    def __init__(self) -> None:
        self.calls: list[str] = []
        #: The standing bid, as its rank from 0 (1C) to 34 (7N); -1 before any.
        self.last_bid = -1
        #: Who made it, counted from the dealer: 0 to 3.
        self.last_bidder = -1
        #: 0 undoubled, 1 doubled, 2 redoubled.
        self.doubled = 0
        #: Passes since the last bid, double or redouble.
        self.passes = 0

    @property
    def to_call(self) -> int:
        """Who calls next, counted from the dealer: 0 to 3."""
        return len(self.calls) % 4

    @property
    def finished(self) -> bool:
        if self.last_bid < 0:
            return self.passes == 4
        return self.passes == 3

    def legal(self) -> np.ndarray:
        """One entry per call of `CALLS`, True for the legal ones."""
        mask = np.zeros(len(CALLS), dtype=bool)
        mask[0] = True
        if self.last_bid >= 0:
            ours = (self.last_bidder - self.to_call) % 2 == 0
            mask[1] = not ours and self.doubled == 0
            mask[2] = ours and self.doubled == 1
        mask[FIRST_BID + self.last_bid + 1 :] = True
        return mask

    def add(self, call: str) -> None:
        i = CALL_ID[call] - 1
        if i >= FIRST_BID:
            self.last_bid, self.last_bidder = i - FIRST_BID, self.to_call
            self.doubled, self.passes = 0, 0
        elif i == 0:
            self.passes += 1
        else:
            self.doubled, self.passes = i, 0
        self.calls.append(call)
