"""Duplicate scores, IMPs, board rotation, and scores across contracts."""

from __future__ import annotations

import pytest

from score import dealer, expected_score, imps, level_scores, score, vulnerability, vulnerable


@pytest.mark.parametrize(
    ("level", "denom", "doubled", "vul", "tricks", "expected"),
    [
        (3, "N", 0, False, 9, 400),
        (4, "S", 0, True, 10, 620),
        (1, "N", 0, False, 8, 120),
        (2, "H", 1, False, 8, 470),
        (1, "N", 2, False, 7, 560),
        (6, "S", 0, False, 12, 980),
        (7, "N", 0, True, 13, 2220),
        (4, "S", 0, True, 9, -100),
        (4, "S", 1, True, 7, -800),
        (4, "S", 1, False, 6, -800),
        (4, "S", 2, False, 8, -600),
        (3, "N", 1, True, 11, 1150),
    ],
)
def test_score(level, denom, doubled, vul, tricks, expected):
    assert score(level, denom, doubled, vul, tricks) == expected


def test_imps():
    assert [imps(d) for d in (0, 10, 20, 450, -50, 5000)] == [0, 0, 1, 10, -2, 24]


def test_board_rotation():
    assert [dealer(b) for b in (1, 2, 5)] == ["N", "E", "N"]
    assert [vulnerability(b) for b in (1, 2, 3, 4, 17)] == ["-", "NS", "EW", "all", "-"]
    assert vulnerable(2, "S") and not vulnerable(2, "E")


def test_level_scores():
    # Ten tricks in spades, vulnerable: 1S+3 up to 4S= make, 5S-1 to 7S-3 go down.
    assert level_scores("S", 0, True, 10) == (170, 170, 170, 620, -100, -200, -300)


def test_expected_score():
    # 4S vulnerable that makes half the time: (620 - 100) / 2.
    chances = [0.0] * 14
    chances[9] = chances[10] = 0.5
    assert expected_score(4, "S", 0, True, chances) == 260
    with pytest.raises(ValueError):
        expected_score(4, "S", 0, True, [1.0])
