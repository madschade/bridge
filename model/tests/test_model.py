"""Par, encoding, and measuring bidding against par, on a one-opening system
and a small corpus."""

from __future__ import annotations

from bridgesim.corpus import TRICK_COLUMNS, Board
from model.encode import CALL_ID, MAX_CALLS, auction_vector, hand_vector
from model.measure import Summary, measure, system_bid
from model.par import best_score, par_score
from score.duplicate import imps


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
    assert best_score(Board(1, 2, {}, tricks), "NS") == 620
    # East-West make nothing, so they do best to pass.
    assert best_score(Board(1, 2, {}, tricks), "EW") == 0


def test_measure_scores_each_board_against_par(setup):
    corpus, lib = setup.corpus, setup.library
    results = list(measure(system_bid("tiny", lib), corpus))
    assert [r.board for r in results] == list(range(1, len(corpus) + 1))
    summary = Summary()
    for r in results:
        assert r.par == par_score(corpus.board(r.board))
        assert r.imps == abs(imps(r.score - r.par))
        if r.bidding.contract is None:
            assert r.tricks is None and r.score == 0
        summary.add(r)
    assert summary.boards == len(corpus) and summary.imps == sum(r.imps for r in results)


def test_measure_takes_a_range_of_boards(setup):
    corpus, lib = setup.corpus, setup.library
    assert [r.board for r in measure(system_bid("tiny", lib), corpus, 3, first=4)] == [4, 5, 6]


def test_encoding():
    hand = hand_vector(("SA", "C2"))
    assert hand.sum() == 2 and hand[0] == 1 and hand[51] == 1
    calls, length = auction_vector(["1S", "P"])
    assert length == 2 and list(calls[:3]) == [CALL_ID["1S"], CALL_ID["P"], 0]
    assert len(calls) == MAX_CALLS
