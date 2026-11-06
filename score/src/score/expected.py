"""Scores across contracts: every level of a strain for a known number of
tricks, and the expected score of a contract over a spread of tricks."""

from __future__ import annotations

from collections.abc import Sequence

from bridgetypes.deck import HAND_SIZE
from bridgetypes.doubled import Doubled
from bridgetypes.suits import Strain

from .duplicate import score

LEVELS = range(1, 8)


def level_scores(denom: Strain, doubled: Doubled, vul: bool, tricks: int) -> tuple[int, ...]:
    """Declarer's score in `denom` at each level from 1 to 7, when declarer
    takes `tricks`: index 0 is the one level, index 6 the grand slam."""
    return tuple(score(level, denom, doubled, vul, tricks) for level in LEVELS)


def expected_score(
    level: int, denom: Strain, doubled: Doubled, vul: bool, chances: Sequence[float]
) -> float:
    """Declarer's expected score, where `chances[t]` is the chance that
    declarer takes `t` tricks, for `t` from 0 to 13."""
    if len(chances) != HAND_SIZE + 1:
        raise ValueError(f"chances has {len(chances)} entries, one for each of 0 to 13 tricks")
    return sum(p * score(level, denom, doubled, vul, t) for t, p in enumerate(chances))
