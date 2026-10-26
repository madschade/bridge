"""The par score of a deal.

Par is the result when both sides know every card and bid perfectly: each side
bids on while it gains by doing so, sacrificing when going down doubled costs
less than letting the opponents make their contract. The par score is the
score of the contract where that stops. It comes from the deal's double-dummy
tricks, its dealer and its vulnerability alone.
"""

from __future__ import annotations

import dds3

from bridgesim.corpus import DECLARERS, Board
from score import dealer, vulnerability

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
