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
from .contract import Contract
from .doubled import Doubled
from .seats import Seat, Side


@dataclass(frozen=True, slots=True)
class Auction:
    """A sequence of calls, the first by `dealer`, the rest going clockwise."""

    calls: tuple[Call, ...] = ()
    dealer: Seat = Seat.NORTH

    def __len__(self) -> int:
        return len(self.calls)

    def seat_of(self, i: int) -> Seat:
        """Who made call `i`."""
        return self.dealer.after(i)

    @property
    def seat(self) -> Seat:
        """Who calls next."""
        return self.seat_of(len(self.calls))

    def then(self, call: Call) -> Auction:
        return Auction((*self.calls, call), self.dealer)

    @property
    def path(self) -> str:
        return "/".join(c.segment for c in self.calls)

    # -- who called what --
    # Each query returns `(index, call)` pairs in auction order; `seat_of(index)`
    # made the call. `seat` or `side` keeps one seat's or one side's calls;
    # `after` and `before` keep the calls strictly between two indices.

    def calls_by(
        self,
        *,
        seat: Seat | None = None,
        side: Side | None = None,
        after: int = -1,
        before: int | None = None,
    ) -> list[tuple[int, Call]]:
        # A seat calls every fourth call and a side every second, so the calls
        # kept are one stride through the auction.
        if seat is not None:
            if side is not None and seat.side is not side:
                return []
            first, step = self.dealer.steps_to(seat), 4
        elif side is not None:
            first, step = self.dealer.steps_to(side.seats[0]) % 2, 2
        else:
            first, step = 0, 1
        start = max(after + 1, 0)
        start += (first - start) % step
        end = len(self.calls) if before is None else min(before, len(self.calls))
        calls = self.calls
        return [(i, calls[i]) for i in range(start, end, step)]

    def bids_by(
        self,
        *,
        seat: Seat | None = None,
        side: Side | None = None,
        after: int = -1,
        before: int | None = None,
    ) -> list[tuple[int, Bid]]:
        """The bids among `calls_by`: no passes, doubles or redoubles."""
        where = self.calls_by(seat=seat, side=side, after=after, before=before)
        return [(i, c) for i, c in where if isinstance(c, Bid)]

    def actions_by(
        self,
        *,
        seat: Seat | None = None,
        side: Side | None = None,
        after: int = -1,
        before: int | None = None,
    ) -> list[tuple[int, Call]]:
        """The calls among `calls_by` that are not passes."""
        where = self.calls_by(seat=seat, side=side, after=after, before=before)
        return [(i, c) for i, c in where if c.acts]

    def entries_by(
        self,
        *,
        seat: Seat | None = None,
        side: Side | None = None,
        after: int = -1,
        before: int | None = None,
    ) -> list[tuple[int, Call]]:
        """The bids and doubles among `calls_by`: the calls a side comes in with."""
        where = self.calls_by(seat=seat, side=side, after=after, before=before)
        return [(i, c) for i, c in where if c.enters]

    def opening(self) -> tuple[int, Bid] | None:
        """The first bid, and its index."""
        for i, c in enumerate(self.calls):
            if isinstance(c, Bid):
                return i, c
        return None

    def trailing_passes(self) -> int:
        """Passes since the last call that was not one."""
        n = 0
        for c in reversed(self.calls):
            if c.acts:
                break
            n += 1
        return n

    # -- standing state --

    def last_bid(self) -> tuple[Bid, Seat] | None:
        """The standing bid and the seat that made it."""
        for i in range(len(self.calls) - 1, -1, -1):
            c = self.calls[i]
            if isinstance(c, Bid):
                return c, self.seat_of(i)
        return None

    def doubled_state(self) -> Doubled:
        """Whether the standing bid is doubled or redoubled."""
        state = Doubled.UNDOUBLED
        for c in self.calls:
            match c:
                case Bid():
                    state = Doubled.UNDOUBLED
                case Double():
                    state = Doubled.DOUBLED
                case Redouble():
                    state = Doubled.REDOUBLED
        return state

    @property
    def declarer(self) -> Seat | None:
        """The first of the side that made the standing bid to name its strain.
        None before any bid."""
        last = self.last_bid()
        if last is None:
            return None
        bid, seat = last
        for i, c in self.bids_by(side=seat.side):
            if c.strain == bid.strain:
                return self.seat_of(i)
        return seat

    @property
    def contract(self) -> Contract | None:
        """The standing bid, doubled as it stands, played by `declarer`. None
        before any bid, and when the auction is passed out."""
        last = self.last_bid()
        declarer = self.declarer
        if last is None or declarer is None:
            return None
        bid, _ = last
        return Contract(bid.level, bid.strain, declarer, self.doubled_state())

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
        ours = bidder_seat.side is self.seat.side
        dbl = self.doubled_state()
        match call:
            case Double():
                # Only an opponent's undoubled bid may be doubled.
                return not ours and dbl is Doubled.UNDOUBLED
            case Redouble():
                # Only an opponent's double of OUR bid may be redoubled.
                return ours and dbl is Doubled.DOUBLED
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


def parse_path(path: str, dealer: Seat = Seat.NORTH) -> Auction:
    """The auction a path names, `1C/P/1H`, dealt by `dealer`."""
    if not path:
        return Auction(dealer=dealer)
    return Auction(tuple(parse_call(s) for s in path.split("/")), dealer)
