"""`HandClass`: the counts a hand class derives from its shape and honours."""

from __future__ import annotations

from bidc.core.hands.models import HandClass
from bridgetypes.by_suit import BySuit


def test_support_points_exclude_the_trump_suit():
    # S5 H3 D3 C2 -> the club doubleton is worth 1, trump shortness is not counted.
    h = HandClass(BySuit(2, 3, 3, 5), 10)
    assert h.support_points("S") == 11
    # With spades as a side suit, its length contributes nothing either way.
    assert h.support_points("H") == 11


def test_rule_of_20():
    h = HandClass(BySuit(1, 2, 5, 5), 11)  # 5-5 in the majors
    assert h.rule_of_20() == 21


def test_dummy_points_scale_with_trump_length():
    """A short side suit is worth what the trumps can ruff there: 5/3/1 with four
    trumps, 3/2/1 with three, nothing with two. The app's matcher counts the
    same way (the soundness invariant)."""
    # shape is (C, D, H, S)
    four = HandClass(BySuit(3, 1, 4, 5), 7)  # trump H, four of them; singleton D
    three = HandClass(BySuit(4, 1, 3, 5), 7)  # trump H, three; singleton D
    two = HandClass(BySuit(5, 1, 2, 5), 7)  # trump H, two; singleton D
    assert four.support_points("H") == 7 + 3
    assert three.support_points("H") == 7 + 2
    assert two.support_points("H") == 7
    assert HandClass(BySuit(4, 0, 3, 6), 5).support_points("H") == 5 + 3  # a void, three trumps
