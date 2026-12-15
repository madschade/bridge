"""How far a way of bidding falls from par.

Each deal in the corpus is bid, and the contract it reaches is scored from the
deal's double-dummy tricks and compared with the deal's par score. The
difference in IMPs, whichever side it favours, is what the bidding gave away;
when the two sides bid differently, the side it favours did the better job.
"""

from __future__ import annotations

import heapq
from collections import Counter
from collections.abc import Callable, Iterator
from dataclasses import dataclass, field
from typing import TypedDict

from bridgesim.core.hand import Bidding, BiddingJson, bid_hand
from bridgesim.core.library import Library, Lineup, Team
from bridgetypes.board import dealer, vulnerable
from bridgetypes.seats import Side
from deals.core.corpus import Board, Corpus
from deals.core.par import par_score
from score.duplicate import imps, score

#: The bands of `Summary.bands`: boards whose IMPs from par fall in each.
BANDS = ((0, 0), (1, 2), (3, 5), (6, 9), (10, 24))


class BoardResultJson(TypedDict):
    board: int
    bidding: BiddingJson
    tricks: int | None
    score: int
    par: int
    imps: int


@dataclass(frozen=True, slots=True)
class BoardResult:
    board: int
    bidding: Bidding
    #: Declarer's tricks in the contract; None when the board was passed out.
    tricks: int | None
    #: North-South's score, and North-South's par score.
    score: int
    par: int

    @property
    def ns_imps(self) -> int:
        """North-South's IMPs against par: positive when they beat it."""
        return imps(self.score - self.par)

    @property
    def imps(self) -> int:
        """IMPs from par, whichever side the difference favours."""
        return abs(self.ns_imps)

    @property
    def contract(self) -> str:
        """The contract as `4S` or `3NX`, or `passed out`."""
        c = self.bidding.contract
        return "passed out" if c is None else c.text

    def to_json(self) -> BoardResultJson:
        return BoardResultJson(
            board=self.board,
            bidding=self.bidding.to_json(),
            tricks=self.tricks,
            score=self.score,
            par=self.par,
            imps=self.imps,
        )


#: A way of bidding: the auction of a board.
type Bid = Callable[[Board], Bidding]


def system_bid(system: str, library: Library | None = None) -> Bid:
    """Bidding by `system` in all four seats."""
    team = Team(system)
    lineup = Lineup(team, team)
    return lambda board: bid_hand(board.deal, lineup, dealer(board.board), library)


def measure(
    bid: Bid,
    corpus: Corpus,
    n: int | None = None,
    first: int = 1,
    seed: int = 1,
) -> Iterator[BoardResult]:
    """Bid boards `first` onward of `seed` with `bid`, and score each against
    par: `n` boards, or every board from `first` when `n` is None."""
    last = first + n - 1 if n is not None else None
    for board in corpus.boards(seed):
        if board.board < first:
            continue
        if last is not None and board.board > last:
            break
        yield result(board, bid(board), par_score(board))


def result(board: Board, bidding: Bidding, par: int) -> BoardResult:
    """The board's auction scored from its tricks, against its par score."""
    contract = bidding.contract
    if contract is None:
        return BoardResult(board.board, bidding, None, 0, par)
    tricks = board.declarer_tricks(contract)
    declarer_score = score(
        contract.level,
        contract.denom,
        contract.doubled,
        vulnerable(board.board, contract.declarer),
        tricks,
    )
    ns_score = declarer_score if contract.declarer.side is Side.NS else -declarer_score
    return BoardResult(board.board, bidding, tricks, ns_score, par)


@dataclass
class Summary:
    """Results totalled as they come: the IMPs given away, in all and by the
    contract reached, and the boards that gave away most."""

    worst_kept: int = 10
    boards: int = 0
    imps: int = 0
    #: North-South's IMPs against par, added up with their signs.
    ns_imps: int = 0
    unfound: int = 0
    bands: Counter[tuple[int, int]] = field(default_factory=Counter)
    #: Boards and IMPs from par, by the contract reached.
    by_contract: Counter[str] = field(default_factory=Counter)
    imps_by_contract: Counter[str] = field(default_factory=Counter)
    #: The boards furthest from par, as a heap of (imps, board, result).
    _worst: list[tuple[int, int, BoardResult]] = field(default_factory=list)

    def add(self, r: BoardResult) -> None:
        self.boards += 1
        self.imps += r.imps
        self.ns_imps += r.ns_imps
        self.unfound += r.bidding.unfound
        self.bands[next(b for b in BANDS if b[0] <= r.imps <= b[1])] += 1
        self.by_contract[r.contract] += 1
        self.imps_by_contract[r.contract] += r.imps
        heapq.heappush(self._worst, (r.imps, r.board, r))
        if len(self._worst) > self.worst_kept:
            heapq.heappop(self._worst)

    @property
    def imps_per_board(self) -> float:
        return self.imps / self.boards if self.boards else 0.0

    @property
    def worst(self) -> list[BoardResult]:
        return [r for _, _, r in sorted(self._worst, key=lambda w: (-w[0], w[1]))]

    def text(self) -> str:
        ns = self.ns_imps / self.boards if self.boards else 0.0
        lines = [
            f"{self.boards} boards, {self.imps} IMPs from par: {self.imps_per_board:.2f} a board",
            f"North-South against par: {ns:+.2f} IMPs a board; East-West {-ns:+.2f}",
        ]
        if self.unfound:
            lines.append(f"{self.unfound} calls passed where the system makes none")
        lines += ["", "IMPs from par   boards"]
        for lo, hi in BANDS:
            label = str(lo) if lo == hi else f"{lo}-{hi}"
            n = self.bands[(lo, hi)]
            lines.append(f"  {label:<13} {n:7}  {n / self.boards:6.1%}")
        lines += ["", "contract        boards     IMPs  a board"]
        for c, total in self.imps_by_contract.most_common(15):
            n = self.by_contract[c]
            lines.append(f"  {c:<13} {n:7} {total:8}  {total / n:7.2f}")
        lines += ["", "furthest from par"]
        for r in self.worst:
            c = r.bidding.contract
            where = r.contract if c is None else f"{r.contract} by {c.declarer}, {r.tricks} tricks"
            lines.append(
                f"  board {r.board:<6} {r.imps:2} IMPs  {where}: {r.score:+d}, par {r.par:+d}"
                f"   {r.bidding}"
            )
        return "\n".join(lines)
