"""`Range`: membership, intersection, shifting, and how it reads and exports."""

from __future__ import annotations

import pytest

from bidc.core.hands.constraints.range import Range


def test_a_range_contains_its_ends_and_nothing_past_them():
    r = Range(12, 14)
    assert [v for v in range(10, 17) if r.contains(v)] == [12, 13, 14]


def test_an_open_end_is_unbounded():
    assert Range(12, None).contains(40)
    assert Range(None, 4).contains(0)
    assert Range().contains(0) and Range().contains(40)


@pytest.mark.parametrize(
    ("a", "b", "both"),
    [
        (Range(12, 17), Range(15, 20), Range(15, 17)),
        (Range(12, None), Range(None, 14), Range(12, 14)),
        (Range(), Range(5, 5), Range(5, 5)),
        (Range(12, 14), Range(15, 17), None),
    ],
)
def test_intersection_keeps_the_values_in_both(a, b, both):
    assert a.intersect(b) == both
    assert b.intersect(a) == both


def test_a_shift_moves_both_ends():
    assert Range(25, 30).shift(-15) == Range(10, 15)


def test_a_floor_shifted_to_zero_or_below_is_no_floor():
    """`team-hcp 25+` opposite 25 or more is no bound on this hand at all."""
    assert Range(25, None).shift(-25) == Range(None, None)
    assert Range(25, None).shift(-30) == Range(None, None)


def test_a_ceiling_shifted_below_zero_is_kept():
    """It admits no hand, which is the honest reading."""
    assert Range(None, 10).shift(-12) == Range(None, -2)
    assert not Range(None, 10).shift(-12).contains(0)


@pytest.mark.parametrize(
    ("r", "text", "json"),
    [
        (Range(12, 14), "12-14", {"min": 12, "max": 14}),
        (Range(5, 5), "5", {"min": 5, "max": 5}),
        (Range(12, None), "12+", {"min": 12}),
        (Range(None, 4), "<=4", {"max": 4}),
        (Range(), "any", {}),
    ],
)
def test_a_range_reads_as_a_rule_writes_it_and_exports_only_its_ends(r, text, json):
    assert str(r) == text
    assert r.to_json() == json
