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

from bridgesim.corpus import DECLARERS, STRAINS, Board
from score.duplicate import dealer, vulnerability, vulnerable
from score.expected import level_scores

#: DDS lists strains spades, hearts, diamonds, clubs, notrump.
_DDS_STRAINS = ("s", "h", "d", "c", "nt")
_DDS_VUL = {"-": 0, "all": 1, "NS": 2, "EW": 3}


def par_score(board: Board) -> int:
    """North-South's par score; East-West's is its negative."""
    table = [[board.tricks[f"{s}_{d}"] for d in DECLARERS] for s in _DDS_STRAINS]
    result = dds3.dealer_par(
        {"res_table": table},
        "NESW".index(dealer(board.board)),
        _DDS_VUL[vulnerability(board.board)],
    )
    return result["score"]


def best_score(board: Board, side: str) -> int:
    """The most `side` (`NS` or `EW`) scores in any contract one of them
    declares, undoubled: the side's result when the opponents never bid. It is
    0 when every contract goes down, since the side can pass."""
    best = 0
    for seat in side:
        vul = vulnerable(board.board, seat)
        for strain, denom in zip(STRAINS, "CDHSN", strict=True):
            best = max(best, max(_levels(denom, vul, board.tricks[f"{strain}_{seat.lower()}"])))
    return best


@cache
def _levels(denom: str, vul: bool, tricks: int) -> tuple[int, ...]:
    return level_scores(denom, 0, vul, tricks)
