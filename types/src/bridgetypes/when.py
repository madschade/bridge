"""`when`: the hand a call needs, as an export writes it and a bidder reads it.

A `When` bounds metrics of the hand. Every key present must hold: the
top-level keys, the `anyOf` (one of its cases), and each group in `allOf`.
`notes` are text for people and are never evaluated. `{}` holds for every hand.
Suit keys are letters, `C D H S`.
"""

from __future__ import annotations

from typing import NotRequired, Required, TypedDict


class Limits(TypedDict, total=False):
    """A range: at least `min`, at most `max`; a bound left out is open."""

    min: int
    max: int


class TrumpLimits(Limits):
    """A range of a metric counted for one trump suit."""

    trump: Required[str]


class LongerThan(TypedDict):
    """Suit `longer` has more cards than suit `shorter`, or as many when
    `orEqual`."""

    longer: str
    shorter: str
    orEqual: NotRequired[bool]


class When(TypedDict, total=False):
    hcp: Limits
    #: HCP plus a point for each card past four in a suit.
    totalPoints: Limits
    #: HCP plus shortness points, as dummy for `trump`.
    supportPoints: TrumpLimits
    #: HCP plus the lengths of the two longest suits.
    ruleOf20: Limits
    #: Cards held, by suit.
    length: dict[str, Limits]
    #: Cards in the shortest suit.
    shortness: Limits
    #: How many suits are exactly two long.
    doubletons: Limits
    aces: Limits
    kings: Limits
    #: The HCP of the queens and jacks.
    qj: Limits
    #: How many of the ace, king and queen, by suit.
    top: dict[str, Limits]
    #: How many of the ace and king, by suit.
    ak: dict[str, Limits]
    #: Aces and kings outside `trump`.
    sideAk: TrumpLimits
    longer: list[LongerThan]
    notes: list[str]
    anyOf: list[When]
    allOf: list[When]


#: Every key a `When` may hold.
KEYS: frozenset[str] = When.__optional_keys__ | When.__required_keys__
