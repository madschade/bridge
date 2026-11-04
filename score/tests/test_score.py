"""Duplicate scores, IMPs, board rotation, and scores across contracts."""

from __future__ import annotations

import pytest

from bridgetypes.doubled import Doubled
from bridgetypes.seats import Seat
from bridgetypes.suits import Strain
from bridgetypes.vulnerability import Vulnerability
from score.duplicate import dealer, imps, score, vulnerability, vulnerable
from score.expected import expected_score, level_scores

C, D, H, S, NT = Strain
X0, X1, X2 = Doubled


@pytest.mark.parametrize(
    ("level", "denom", "doubled", "vul", "tricks", "expected"),
    [
        (3, NT, X0, False, 9, 400),
        (4, S, X0, True, 10, 620),
        (1, NT, X0, False, 8, 120),
        (2, H, X1, False, 8, 470),
        (1, NT, X2, False, 7, 560),
        (6, S, X0, False, 12, 980),
        (7, NT, X0, True, 13, 2220),
        (4, S, X0, True, 9, -100),
        (4, S, X1, True, 7, -800),
        (4, S, X1, False, 6, -800),
        (4, S, X2, False, 8, -600),
        (3, NT, X1, True, 11, 1150),
    ],
)
def test_score(level, denom, doubled, vul, tricks, expected):
    assert score(level, denom, doubled, vul, tricks) == expected


def test_imps():
    assert [imps(d) for d in (0, 10, 20, 450, -50, 5000)] == [0, 0, 1, 10, -2, 24]


def test_board_rotation():
    assert [dealer(b) for b in (1, 2, 5)] == [Seat.NORTH, Seat.EAST, Seat.NORTH]
    V = Vulnerability
    assert [vulnerability(b) for b in (1, 2, 3, 4, 17)] == [V.NONE, V.NS, V.EW, V.ALL, V.NONE]
    assert vulnerable(2, Seat.SOUTH) and not vulnerable(2, Seat.EAST)


def test_level_scores():
    # Ten tricks in spades, vulnerable: 1S+3 up to 4S= make, 5S-1 to 7S-3 go down.
    assert level_scores(S, X0, True, 10) == (170, 170, 170, 620, -100, -200, -300)


def test_expected_score():
    # 4S vulnerable that makes half the time: (620 - 100) / 2.
    chances = [0.0] * 14
    chances[9] = chances[10] = 0.5
    assert expected_score(4, S, X0, True, chances) == 260
    with pytest.raises(ValueError):
        expected_score(4, S, X0, True, [1.0])
