"""Par, and the best score a side reaches alone, from a deal's double-dummy tricks."""

from __future__ import annotations

from bridgetypes.seats import Side
from deals.core.corpus import TRICK_COLUMNS, Board
from deals.core.par import best_score, par_score


def test_par_score_is_the_game_neither_side_can_beat():
    # North-South take 9 tricks in notrump and 7 elsewhere; East-West take 4
    # everywhere, too few for any sacrifice to cost less than 3NT's 400.
    tricks = {c: 4 for c in TRICK_COLUMNS}
    tricks |= {f"{s}_{d}": 7 for s in ("c", "d", "h", "s") for d in ("n", "s")}
    tricks |= {"nt_n": 9, "nt_s": 9}
    assert par_score(Board(1, 1, {}, tricks)) == 400


def test_best_score_is_the_most_a_side_makes_alone():
    tricks = {c: 4 for c in TRICK_COLUMNS}
    tricks |= {f"{s}_{d}": 7 for s in ("c", "d", "h", "s") for d in ("n", "s")}
    tricks |= {"nt_n": 9, "s_s": 10}
    # Board 2: North-South vulnerable. 4S by South makes 620; 3NT only 600.
    assert best_score(Board(1, 2, {}, tricks), Side.NS) == 620
    # East-West make nothing, so they do best to pass.
    assert best_score(Board(1, 2, {}, tricks), Side.EW) == 0
