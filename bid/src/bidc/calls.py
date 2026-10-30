"""Calls, auctions, and the laws of bridge.

This module is the source of "every bid a player should be able to make". The
compiler never guesses which calls exist at a position — it asks
`legal_calls()`, which derives them from the laws:

  * a bid must outrank the standing bid
  * a double acts only on an opponent's standing bid, not already doubled
  * a redouble acts only on an opponent's standing double
  * pass is always legal
  * the auction ends on three passes after a bid, or four passes from the start

A call's `segment` is its spelling in an emitted path: `1C`, `3N`, `P`, `X`, `XX`.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import IntEnum
from functools import cache

from .hands import STRAINS

STRAIN_RANK = {s: i for i, s in enumerate(STRAINS)}  # C<D<H<S<N

SUIT_SYMBOL = {"C": "♣", "D": "♦", "H": "♥", "S": "♠", "N": "NT"}
SUIT_NAME = {"C": "clubs", "D": "diamonds", "H": "hearts", "S": "spades"}


class Kind(IntEnum):
    BID = 0
    PASS = 1
    DOUBLE = 2
    REDOUBLE = 3


@dataclass(frozen=True, slots=True, order=True)
class Call:
    kind: Kind
    level: int = 0
    strain: str = ""

    # -- constructors --

    @staticmethod
    def bid(level: int, strain: str) -> Call:
        if not 1 <= level <= 7 or strain not in STRAIN_RANK:
            raise ValueError(f"illegal bid {level}{strain}")
        return Call(Kind.BID, level, strain)

    # -- predicates --

    @property
    def is_bid(self) -> bool:
        return self.kind is Kind.BID

    @property
    def rank(self) -> int:
        """Ordering among bids: 1C is 0, 7N is 34."""
        if not self.is_bid:
            raise ValueError("only bids have rank")
        return (self.level - 1) * 5 + STRAIN_RANK[self.strain]

    # -- text --

    @property
    def segment(self) -> str:
        match self.kind:
            case Kind.BID:
                return f"{self.level}{self.strain}"
            case Kind.PASS:
                return "P"
            case Kind.DOUBLE:
                return "X"
            case Kind.REDOUBLE:
                return "XX"

    @property
    def display(self) -> str:
        if self.is_bid:
            return (
                f"{self.level}NT"
                if self.strain == "N"
                else f"{self.level}{SUIT_SYMBOL[self.strain]}"
            )
        return {Kind.PASS: "Pass", Kind.DOUBLE: "X", Kind.REDOUBLE: "XX"}[self.kind]

    def to_json(self) -> dict:
        if self.is_bid:
            return {"kind": "bid", "level": self.level, "strain": self.strain}
        return {
            "kind": {Kind.PASS: "pass", Kind.DOUBLE: "double", Kind.REDOUBLE: "redouble"}[self.kind]
        }

    def __str__(self) -> str:
        return self.segment


PASS = Call(Kind.PASS)
DOUBLE = Call(Kind.DOUBLE)
REDOUBLE = Call(Kind.REDOUBLE)


@cache
def all_bids() -> tuple[Call, ...]:
    return tuple(Call.bid(lv, st) for lv in range(1, 8) for st in STRAINS)


def parse_call(segment: str) -> Call:
    if segment == "P":
        return PASS
    if segment == "X":
        return DOUBLE
    if segment == "XX":
        return REDOUBLE
    if len(segment) == 2 and segment[0].isdigit():
        return Call.bid(int(segment[0]), segment[1])
    if segment.upper().endswith("NT") and segment[0].isdigit():
        return Call.bid(int(segment[0]), "N")
    raise ValueError(f"not a call: {segment!r}")


# --- Auction --------------------------------------------------------------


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

    # -- standing state --

    def last_bid(self) -> tuple[Call, int] | None:
        """The standing bid and the seat that made it."""
        for i in range(len(self.calls) - 1, -1, -1):
            if self.calls[i].is_bid:
                return self.calls[i], i % 4
        return None

    def doubled_state(self) -> int:
        """0 undoubled, 1 doubled, 2 redoubled — relative to the standing bid."""
        state = 0
        for c in self.calls:
            if c.is_bid:
                state = 0
            elif c.kind is Kind.DOUBLE:
                state = 1
            elif c.kind is Kind.REDOUBLE:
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
        for i, c in enumerate(self.calls):
            if c.is_bid and c.strain == bid.strain and (i - seat) % 2 == 0:
                return i % 4
        return seat

    @property
    def finished(self) -> bool:
        """Three passes after a bid, or four passes from the start."""
        n = len(self.calls)
        if n < 4:
            return False
        three_passes = all(c.kind is Kind.PASS for c in self.calls[-3:])
        if three_passes and any(c.is_bid for c in self.calls[:-3]):
            return True
        return n == 4 and all(c.kind is Kind.PASS for c in self.calls)

    @property
    def only_passes(self) -> bool:
        """One to three passes and nothing else: no one has opened yet.

        Opening does not depend on how many players passed before, so this
        position is the root again from the next seat. The graph stops here
        rather than compiling the whole system once more per leading pass.
        """
        return 0 < len(self.calls) < 4 and all(c.kind is Kind.PASS for c in self.calls)

    # -- legality --

    def is_legal(self, call: Call) -> bool:
        if self.finished:
            return False
        if call.kind is Kind.PASS:
            return True

        standing = self.last_bid()

        if call.is_bid:
            return standing is None or call.rank > standing[0].rank

        if standing is None:
            return False  # nothing to double or redouble
        _, bidder_seat = standing
        ours = (bidder_seat - self.seat) % 4 in (0, 2)
        dbl = self.doubled_state()

        if call.kind is Kind.DOUBLE:
            # Only an opponent's undoubled bid may be doubled.
            return not ours and dbl == 0
        # Only an opponent's double of OUR bid may be redoubled.
        return ours and dbl == 1

    def legal_calls(self) -> list[Call]:
        """Every legal call, in canonical order: Pass, X, XX, then bids."""
        if self.finished:
            return []
        out = [PASS]
        for c in (DOUBLE, REDOUBLE):
            if self.is_legal(c):
                out.append(c)
        out += [b for b in all_bids() if self.is_legal(b)]
        return out


def parse_path(path: str) -> Auction:
    if not path:
        return Auction()
    return Auction(tuple(parse_call(s) for s in path.split("/")))
