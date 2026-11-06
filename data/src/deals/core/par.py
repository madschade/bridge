"""The par score of a deal, and the best score each side can reach alone.

Par is the result when both sides know every card and bid perfectly: each side
bids on while it gains by doing so, sacrificing when going down doubled costs
less than letting the opponents make their contract. The par score is the
score of the contract where that stops. It comes from the deal's double-dummy
tricks, its dealer and its vulnerability alone.
"""

from __future__ import annotations

from functools import cache

import dds3

from bridgetypes.board import dealer, vulnerability, vulnerable
from bridgetypes.dds import DDS_STRAINS
from bridgetypes.doubled import Doubled
from bridgetypes.seats import Seat, Side
from bridgetypes.suits import Strain
from bridgetypes.vulnerability import Vulnerability
from score.expected import level_scores

from .corpus import Board, column

_DDS_VUL = {Vulnerability.NONE: 0, Vulnerability.ALL: 1, Vulnerability.NS: 2, Vulnerability.EW: 3}


def par_score(board: Board) -> int:
    """North-South's par score; East-West's is its negative."""
    table = [[board.tricks[column(s, d)] for d in Seat] for s in DDS_STRAINS]
    result = dds3.dealer_par(
        {"res_table": table},
        dealer(board.board).order,
        _DDS_VUL[vulnerability(board.board)],
    )
    return result["score"]


def best_score(board: Board, side: Side) -> int:
    """The most `side` scores in any contract one of them declares, undoubled:
    the side's result when the opponents never bid. It is 0 when every contract
    goes down, since the side can pass."""
    best = 0
    for seat in side.seats:
        vul = vulnerable(board.board, seat)
        for strain in Strain:
            best = max(best, max(_levels(strain, vul, board.tricks[column(strain, seat)])))
    return best


@cache
def _levels(denom: Strain, vul: bool, tricks: int) -> tuple[int, ...]:
    return level_scores(denom, Doubled.UNDOUBLED, vul, tricks)
