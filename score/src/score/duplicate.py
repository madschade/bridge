"""Duplicate scoring: the score of a result, and IMPs.

`score(4, Strain.SPADES, Doubled.UNDOUBLED, vul=False, tricks=11)` is 450;
`imps(450 - 420)` is 1.
"""

from __future__ import annotations

from bisect import bisect_right

from bridgetypes.deck import HAND_SIZE
from bridgetypes.doubled import Doubled
from bridgetypes.suits import Strain


def _per_trick(denom: Strain) -> int:
    """What each trick bid and made is worth: 20 in a minor, 30 otherwise."""
    return 20 if denom in (Strain.CLUBS, Strain.DIAMONDS) else 30


def trick_score(level: int, denom: Strain, doubled: Doubled) -> int:
    """The contracted tricks' score, which counts towards game."""
    return (_per_trick(denom) * level + (10 if denom is Strain.NOTRUMP else 0)) * 2**doubled


def overtrick_score(denom: Strain, doubled: Doubled, vul: bool, over: int) -> int:
    if doubled:
        return over * (200 if vul else 100) * doubled
    return over * _per_trick(denom)


def slam_bonus(level: int, vul: bool) -> int:
    return {6: 750 if vul else 500, 7: 1500 if vul else 1000}.get(level, 0)


def penalty(doubled: Doubled, vul: bool, down: int) -> int:
    """What the defenders score when declarer goes `down`."""
    if doubled is Doubled.UNDOUBLED:
        return down * (100 if vul else 50)
    if vul:
        doubled_penalty = 200 + 300 * (down - 1)
    else:
        doubled_penalty = 100 + 200 * min(down - 1, 2) + 300 * max(down - 3, 0)
    return doubled_penalty * doubled  # redoubled is twice doubled


def score(level: int, denom: Strain, doubled: Doubled, vul: bool, tricks: int) -> int:
    """The declaring side's score: positive when the contract makes.

    `level` is 1 to 7, and `tricks` declarer's total, 0 to 13.
    """
    if not 1 <= level <= 7:
        raise ValueError(f"a contract's level is 1 to 7, not {level}")
    if not 0 <= tricks <= HAND_SIZE:
        raise ValueError(f"declarer takes 0 to {HAND_SIZE} tricks, not {tricks}")
    need = level + 6
    if tricks < need:
        return -penalty(doubled, vul, need - tricks)
    contracted = trick_score(level, denom, doubled)
    total = contracted + 50 * doubled  # the insult: 50 doubled, 100 redoubled
    total += (500 if vul else 300) if contracted >= 100 else 50
    total += slam_bonus(level, vul)
    return total + overtrick_score(denom, doubled, vul, tricks - need)


#: The lower bound of each IMP band: a difference of 20-40 is 1 IMP, and so on.
_IMP_BANDS = (
    20, 50, 90, 130, 170, 220, 270, 320, 370, 430, 500, 600, 750,
    900, 1100, 1300, 1500, 1750, 2000, 2250, 2500, 3000, 3500, 4000,
)  # fmt: skip


def imps(difference: int) -> int:
    """The IMPs a score difference is worth, signed like the difference."""
    n = bisect_right(_IMP_BANDS, abs(difference))
    return n if difference >= 0 else -n
