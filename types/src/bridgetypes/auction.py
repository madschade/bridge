"""An auction, and the laws it follows. The calls in it are `bridgetypes.calls`.

Which calls a player may make at a position comes from here: `legal_calls()`
derives them from the laws, so no caller has to know them:

  * a bid must outrank the standing bid
  * a double acts only on an opponent's standing bid, not already doubled
  * a redouble acts only on an opponent's standing double
  * pass is always legal
  * the auction ends on three passes after a bid, or four passes from the start
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import assert_never

from .calls import (
    DOUBLE,
    PASS,
    REDOUBLE,
    Bid,
    Call,
    Double,
    Pass,
    Redouble,
    all_bids,
    parse_call,
)


@dataclass(frozen=True, slots=True)
class Auction:
    """A sequence of calls from the dealer. Seat n is `n % 4`, dealer is 0."""

    calls: tuple[Call, ...] = ()

    def __len__(self) -> int:
        return len(self.calls)

    @property
    def seat(self) -> int:
        """Seat index (0=dealer) of whoever calls next."""
        return len(self.calls) % 4

    def then(self, call: Call) -> Auction:
        return Auction((*self.calls, call))

    @property
    def path(self) -> str:
        return "/".join(c.segment for c in self.calls)

    # -- who called what --
    # Each query returns `(index, call)` pairs in auction order. A call's seat
    # is `index % 4` and its side `index % 2`, both counted from the dealer.
    # `seat` or `side` keeps one seat's or one side's calls; `after` and
    # `before` keep the calls strictly between two indices.

    def calls_by(
        self,
        *,
        seat: int | None = None,
        side: int | None = None,
        after: int = -1,
        before: int | None = None,
    ) -> list[tuple[int, Call]]:
        end = len(self.calls) if before is None else before
        return [
            (i, c)
            for i, c in enumerate(self.calls[:end])
            if i > after and (seat is None or i % 4 == seat) and (side is None or i % 2 == side)
        ]

    def bids_by(
        self,
        *,
        seat: int | None = None,
        side: int | None = None,
        after: int = -1,
        before: int | None = None,
    ) -> list[tuple[int, Bid]]:
        """The bids among `calls_by`: no passes, doubles or redoubles."""
        where = self.calls_by(seat=seat, side=side, after=after, before=before)
        return [(i, c) for i, c in where if isinstance(c, Bid)]

    def actions_by(
        self,
        *,
        seat: int | None = None,
        side: int | None = None,
        after: int = -1,
        before: int | None = None,
    ) -> list[tuple[int, Call]]:
        """The calls among `calls_by` that are not passes."""
        where = self.calls_by(seat=seat, side=side, after=after, before=before)
        return [(i, c) for i, c in where if c.acts]

    def entries_by(
        self,
        *,
        seat: int | None = None,
        side: int | None = None,
        after: int = -1,
        before: int | None = None,
    ) -> list[tuple[int, Call]]:
        """The bids and doubles among `calls_by`: the calls a side comes in with."""
        where = self.calls_by(seat=seat, side=side, after=after, before=before)
        return [(i, c) for i, c in where if c.enters]

    def opening(self) -> tuple[int, Bid] | None:
        """The first bid, and its index."""
        bids = self.bids_by()
        return bids[0] if bids else None

    def trailing_passes(self) -> int:
        """Passes since the last call that was not one."""
        n = 0
        for c in reversed(self.calls):
            if c.acts:
                break
            n += 1
        return n

    # -- standing state --

    def last_bid(self) -> tuple[Bid, int] | None:
        """The standing bid and the seat that made it."""
        bids = self.bids_by()
        if not bids:
            return None
        i, bid = bids[-1]
        return bid, i % 4

    def doubled_state(self) -> int:
        """0 undoubled, 1 doubled, 2 redoubled — relative to the standing bid."""
        state = 0
        for c in self.calls:
            match c:
                case Bid():
                    state = 0
                case Double():
                    state = 1
                case Redouble():
                    state = 2
        return state

    @property
    def declarer(self) -> int | None:
        """Seat index (0=dealer) of declarer: the first of the side that made
        the standing bid to name its strain. None before any bid."""
        last = self.last_bid()
        if last is None:
            return None
        bid, seat = last
        for i, c in self.bids_by(side=seat % 2):
            if c.strain == bid.strain:
                return i % 4
        return seat

    @property
    def finished(self) -> bool:
        """Three passes after a bid, or four passes from the start."""
        n = len(self.calls)
        if n < 4:
            return False
        if self.trailing_passes() >= 3 and self.bids_by(before=n - 3):
            return True
        return n == 4 and self.trailing_passes() == 4

    @property
    def only_passes(self) -> bool:
        """One to three passes and nothing else: no one has opened yet.

        Opening does not depend on how many players passed before, so this
        position is the root again from the next seat. The graph stops here
        rather than compiling the whole system once more per leading pass.
        """
        return 0 < len(self.calls) < 4 and self.trailing_passes() == len(self.calls)

    # -- legality --

    def is_legal(self, call: Call) -> bool:
        if self.finished:
            return False
        standing = self.last_bid()
        match call:
            case Pass():
                return True
            case Bid():
                return standing is None or call.rank > standing[0].rank
        if standing is None:
            return False  # nothing to double or redouble
        _, bidder_seat = standing
        ours = (bidder_seat - self.seat) % 4 in (0, 2)
        dbl = self.doubled_state()
        match call:
            case Double():
                # Only an opponent's undoubled bid may be doubled.
                return not ours and dbl == 0
            case Redouble():
                # Only an opponent's double of OUR bid may be redoubled.
                return ours and dbl == 1
        assert_never(call)

    def legal_calls(self) -> list[Call]:
        """Every legal call, in canonical order: Pass, X, XX, then bids."""
        if self.finished:
            return []
        out: list[Call] = [PASS]
        for c in (DOUBLE, REDOUBLE):
            if self.is_legal(c):
                out.append(c)
        out += [b for b in all_bids() if self.is_legal(b)]
        return out


def parse_path(path: str) -> Auction:
    if not path:
        return Auction()
    return Auction(tuple(parse_call(s) for s in path.split("/")))
