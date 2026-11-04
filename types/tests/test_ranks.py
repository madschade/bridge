"""`Rank`: order, HCP and honours."""

from __future__ import annotations

import json

from bridgetypes.ranks import POINT_RANKS, Rank


def test_ranks_run_two_to_ace():
    assert "".join(Rank) == "23456789TJQKA"
    assert [r.order for r in Rank] == list(range(13))
    assert Rank.ACE.order > Rank.KING.order > Rank.TWO.order


def test_a_rank_is_its_letter():
    assert Rank.TEN == "T"
    assert Rank("A") is Rank.ACE
    assert "Q" in Rank
    assert json.dumps(Rank.KING) == '"K"'
    assert repr(Rank.JACK) == "'J'"


def test_only_the_four_top_ranks_count_hcp():
    assert {r: r.hcp for r in Rank if r.hcp} == {"A": 4, "K": 3, "Q": 2, "J": 1}
    assert POINT_RANKS == (Rank.ACE, Rank.KING, Rank.QUEEN, Rank.JACK)


def test_the_honours_are_ten_to_ace():
    assert "".join(r for r in Rank if r.honour) == "TJQKA"
