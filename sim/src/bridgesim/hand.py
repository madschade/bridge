"""One deal at one table: the auction, the play, and the score.

A deal is the four hands, `{"N": (...13 cards), "E": ..., "S": ..., "W": ...}`,
each card two characters, suit then rank (`SA`, `HT`, `C2`). Every result is
plain JSON through `to_json`, so a batch can be saved and read back.
"""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass
from typing import Any

from bidc.choose import Choice
from playc.cards import SEATS, next_seat, partner, random_deal
from playc.engine import Contract, Table
from playc.rng import Rng
from playc.runtime import BotSeat, Seat, play_out
from score import duplicate

from . import dd
from .library import Library, Lineup, default_library
from .parallel import boards

Deal = dict[str, tuple[str, ...]]

#: An auction has at most 319 calls; this is far more than any system makes,
#: so reaching it means bidders are trading calls without end.
MAX_CALLS = 120


@dataclass(frozen=True, slots=True)
class Call:
    seat: str
    choice: Choice

    @property
    def call(self) -> str:
        return self.choice.call

    def to_json(self) -> dict[str, Any]:
        return {"seat": self.seat, **self.choice.to_json()}


@dataclass(frozen=True, slots=True)
class Bidding:
    dealer: str
    calls: tuple[Call, ...]
    #: None when all four players passed.
    contract: Contract | None

    @property
    def auction(self) -> list[str]:
        return [c.call for c in self.calls]

    @property
    def unfound(self) -> int:
        """Calls for which the bidder's system had no rule, so it passed."""
        return sum(not c.choice.found for c in self.calls)

    def __str__(self) -> str:
        return " ".join(self.auction)

    def to_json(self) -> dict[str, Any]:
        return {
            "dealer": self.dealer,
            "calls": [c.to_json() for c in self.calls],
            "contract": self.contract.to_json() if self.contract else None,
        }


@dataclass(frozen=True, slots=True)
class Play:
    contract: Contract
    #: Tricks won by declarer's side.
    tricks: int
    #: Every card, in the order played; empty when all four players were
    #: double dummy, whose tricks follow from the cards without playing them.
    cards: tuple[str, ...] = ()

    @property
    def result(self) -> int:
        """Over- or undertricks: 0 when the contract makes exactly."""
        return self.tricks - self.contract.tricks_needed

    def to_json(self) -> dict[str, Any]:
        return {
            "contract": self.contract.to_json(),
            "tricks": self.tricks,
            "cards": list(self.cards),
        }


@dataclass(frozen=True, slots=True)
class HandResult:
    board: int
    deal: Deal
    lineup: Lineup
    bidding: Bidding
    #: None when the board was passed out.
    play: Play | None
    #: North-South's score; East-West's is its negative.
    score: int

    @property
    def contract(self) -> Contract | None:
        return self.bidding.contract

    @property
    def vulnerability(self) -> str:
        return duplicate.vulnerability(self.board)

    def to_json(self) -> dict[str, Any]:
        return {
            "board": self.board,
            "dealer": self.bidding.dealer,
            "vulnerability": self.vulnerability,
            "deal": {s: list(self.deal[s]) for s in SEATS},
            "lineup": self.lineup.to_json(),
            "bidding": self.bidding.to_json(),
            "play": self.play.to_json() if self.play else None,
            "score": self.score,
        }


def contract_of(calls: list[tuple[str, str]]) -> Contract | None:
    """The final contract of a finished auction of `(seat, call)`: the last bid,
    doubled as it stands, declared by whichever partner named its strain first."""
    last = next((i for i in range(len(calls) - 1, -1, -1) if calls[i][1][0].isdigit()), None)
    if last is None:
        return None
    seat, bid = calls[last]
    level, denom = int(bid[0]), bid[1]
    doubled = 0
    for _, c in calls[last + 1 :]:
        doubled = {"X": 1, "XX": 2}.get(c, doubled)
    side = {seat, partner(seat)}
    declarer = next(s for s, c in calls if s in side and c[0].isdigit() and c[1] == denom)
    return Contract(level, denom, declarer, doubled)


def _finished(calls: list[str]) -> bool:
    if len(calls) < 4 or any(c != "P" for c in calls[-3:]):
        return False
    return len(calls) == 4 or any(c != "P" for c in calls[:-3])


def bid_hand(
    deal: Deal, lineup: Lineup, dealer: str = "N", library: Library | None = None
) -> Bidding:
    """Bid `deal` from `dealer`: each seat calls by its team's system."""
    lib = library or default_library()
    calls: list[Call] = []
    seat = dealer
    while not _finished([c.call for c in calls]):
        if len(calls) >= MAX_CALLS:
            raise RuntimeError(f"no end to the auction: {' '.join(c.call for c in calls)}")
        bidder = lib.bidder(lineup.team(seat).system)
        calls.append(Call(seat, bidder.choose(deal[seat], [c.call for c in calls])))
        seat = next_seat(seat)
    return Bidding(dealer, tuple(calls), contract_of([(c.seat, c.call) for c in calls]))


def play_hand(
    deal: Deal,
    contract: Contract,
    lineup: Lineup,
    seed: int = 1,
    library: Library | None = None,
) -> Play:
    """Play `deal` in `contract`: each seat plays by its team's strategy."""
    lib = library or default_library()
    rng = Rng(seed)
    seats: dict[str, Seat] = {}
    for s in SEATS:
        team = lineup.team(s)
        # Every seat draws a generator, so a seat's play does not depend on
        # how the others play.
        own = rng.fork()
        if team.double_dummy:
            seats[s] = dd.DoubleDummySeat()
        elif team.strategy:
            seats[s] = BotSeat(lib.bot(team.strategy), own)
        else:
            raise ValueError(f"{team} has no strategy and is not double dummy: it cannot play")
    table = play_out(Table(deal, contract), seats)
    return Play(contract, table.won_by("declarer"), tuple(table.plays))


def run_hand(
    deal: Deal,
    lineup: Lineup,
    board: int = 1,
    seed: int = 1,
    library: Library | None = None,
) -> HandResult:
    """Bid and play `deal` as board `board`, which sets the dealer and
    vulnerability, and score it. When both teams are double dummy, declarer's
    tricks come from the solver without playing the cards."""
    bidding = bid_hand(deal, lineup, duplicate.dealer(board), library)
    contract = bidding.contract
    if contract is None:
        return HandResult(board, deal, lineup, bidding, None, 0)
    if lineup.ns.double_dummy and lineup.ew.double_dummy:
        play = Play(contract, dd.declarer_tricks(deal, contract))
    else:
        play = play_hand(deal, contract, lineup, seed, library)
    declarer_score = duplicate.score(
        contract.level,
        contract.denom,
        contract.doubled,
        duplicate.vulnerable(board, contract.declarer),
        play.tricks,
    )
    score = declarer_score if contract.declarer in "NS" else -declarer_score
    return HandResult(board, deal, lineup, bidding, play, score)


def board_deal(seed: int, board: int) -> tuple[Deal, int]:
    """Board `board` of the run seeded `seed`: its deal and its play seed.

    Each board is made from `seed` and its own number alone, so any board can
    be dealt without dealing the ones before it, and board 734512 is the same
    whichever worker plays it.
    """
    rng = Rng(Rng((seed << 32) ^ board).next_u64())
    return random_deal(rng.fork()), rng.next_u64()


def deals(n: int, seed: int = 1, first: int = 1) -> Iterator[tuple[int, Deal, int]]:
    """`n` random deals as `(board, deal, play seed)`, from board `first`."""
    for board in range(first, first + n):
        yield board, *board_deal(seed, board)


def _run_board(lib: Library, seed: int, board: int, lineup: Lineup) -> HandResult:
    deal, play_seed = board_deal(seed, board)
    return run_hand(deal, lineup, board, play_seed, lib)


def run_batch(
    n: int,
    lineup: Lineup,
    seed: int = 1,
    library: Library | None = None,
    workers: int | None = 1,
    first: int = 1,
) -> Iterator[HandResult]:
    """`run_hand` on `n` random deals from board `first`, yielding each in
    board order as it finishes. `workers` processes share the boards; None is
    one per core."""
    yield from boards(_run_board, (lineup,), n, seed, first, library, workers)
