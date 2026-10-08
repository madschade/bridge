"""Duplicate scoring: boards, vulnerability, the score of a result, and IMPs."""

from __future__ import annotations

from bisect import bisect_right

SEATS = "NESW"

#: Dealer and vulnerability repeat every 16 boards: "-" none, "NS", "EW", "all".
_VUL = (
    "-", "NS", "EW", "all", "NS", "EW", "all", "-",
    "EW", "all", "-", "NS", "all", "-", "NS", "EW",
)  # fmt: skip


def dealer(board: int) -> str:
    """Board 1 is dealt by North, board 2 by East, and so on round the table."""
    return SEATS[(board - 1) % 4]


def vulnerability(board: int) -> str:
    return _VUL[(board - 1) % 16]


def vulnerable(board: int, seat: str) -> bool:
    v = vulnerability(board)
    return v == "all" or (v != "-" and seat in v)


def score(level: int, denom: str, doubled: int, vul: bool, tricks: int) -> int:
    """The declaring side's score: positive when the contract makes.

    `denom` is C D H S or N; `doubled` is 0, 1 or 2; `tricks` is declarer's
    total, 0 to 13.
    """
    need = level + 6
    mult = (1, 2, 4)[doubled]
    if tricks < need:
        down = need - tricks
        if doubled == 0:
            return -down * (100 if vul else 50)
        if vul:
            penalty = 200 + 300 * (down - 1)
        else:
            penalty = 100 + 200 * min(down - 1, 2) + 300 * max(down - 3, 0)
        return -penalty * doubled  # redoubled is twice doubled

    per = 20 if denom in "CD" else 30
    contracted = (per * level + (10 if denom == "N" else 0)) * mult
    total = contracted
    total += 50 * doubled  # the insult: 50 doubled, 100 redoubled
    if contracted >= 100:
        total += 500 if vul else 300
    else:
        total += 50
    if level == 6:
        total += 750 if vul else 500
    elif level == 7:
        total += 1500 if vul else 1000
    over = tricks - need
    if doubled:
        total += over * (200 if vul else 100) * doubled
    else:
        total += over * per
    return total


#: The lower bound of each IMP band: a difference of 20-40 is 1 IMP, and so on.
_IMP_BANDS = (
    20, 50, 90, 130, 170, 220, 270, 320, 370, 430, 500, 600, 750,
    900, 1100, 1300, 1500, 1750, 2000, 2250, 2500, 3000, 3500, 4000,
)  # fmt: skip


def imps(difference: int) -> int:
    """The IMPs a score difference is worth, signed like the difference."""
    n = bisect_right(_IMP_BANDS, abs(difference))
    return n if difference >= 0 else -n
