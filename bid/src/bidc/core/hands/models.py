"""`HandClass`: a hand reduced to what the compiler checks — its shape, its HCP,
and how many aces and kings it holds. `Bounds`: what a set of hand classes is
known to hold.

Also how many HCP values the masks count over. A shape lists its suits in
`Suit` order, clubs first.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Final, NamedTuple

from bridgetypes.by_suit import BySuit
from bridgetypes.deck import MAX_HCP, PER_RANK
from bridgetypes.ranks import Rank

#: Every HCP count a hand can have, 0 up: one more than the most.
HCP_VALUES: Final = MAX_HCP + 1
#: HCP of the queens and jacks in the deck.
QJ_HCP: Final = (Rank.QUEEN.hcp + Rank.JACK.hcp) * PER_RANK

#: Cards held in each suit: `BySuit(2, 3, 3, 5)` holds five spades.
type Shape = BySuit[int]


class Strength(NamedTuple):
    """What a hand's honours come to: its HCP, and how many aces and kings."""

    hcp: int
    aces: int
    kings: int

    def plus(self, other: Strength) -> Strength:
        return Strength(self.hcp + other.hcp, self.aces + other.aces, self.kings + other.kings)


@dataclass(frozen=True, slots=True)
class HandClass:
    """A shape, an HCP count, and how many aces and kings the hand holds."""

    shape: Shape
    hcp: int
    aces: int = 0
    kings: int = 0

    @property
    def strength(self) -> Strength:
        return Strength(self.hcp, self.aces, self.kings)

    def length(self, suit: str) -> int:
        return self.shape.of(suit)

    @property
    def shortest(self) -> int:
        return min(self.shape)

    @property
    def longest(self) -> int:
        return max(self.shape)

    @property
    def doubletons(self) -> int:
        return sum(1 for n in self.shape if n == 2)

    def length_points(self) -> int:
        """+1 per card past four in any suit (long-hand valuation)."""
        return sum(n - 4 for n in self.shape if n > 4)

    def total_points(self) -> int:
        return self.hcp + self.length_points()

    def short_suit_points(self, trump: str) -> int:
        """Dummy points for shortness outside the trump suit. A short suit is
        worth what the trumps can ruff there: with four or more trumps a void 5,
        a singleton 3, a doubleton 1; with only three, 3/2/1; with two or fewer
        nothing, since there is no fit to ruff with."""
        trumps = self.shape.of(trump)
        if trumps <= 2:
            return 0
        scale = (5, 3, 1) if trumps >= 4 else (3, 2, 1)
        # Every suit's shortness, less the trump suit's (which has three or more).
        return sum(scale[n] for n in self.shape if n <= 2)

    def support_points(self, trump: str) -> int:
        return self.hcp + self.short_suit_points(trump)

    def rule_of_20(self) -> int:
        a, b = sorted(self.shape, reverse=True)[:2]
        return self.hcp + a + b

    def is_balanced(self) -> bool:
        """4333, 4432, 5332 — no void, no singleton, at most one doubleton."""
        s = sorted(self.shape)
        return s[0] >= 2 and sum(1 for n in self.shape if n == 2) <= 1

    def __str__(self) -> str:
        lens = "-".join(str(n) for n in reversed(self.shape))  # S-H-D-C
        return f"{lens} {self.hcp}hcp {self.aces}A {self.kings}K"


@dataclass(frozen=True, slots=True)
class Bounds:
    """What a set of hands is known to hold: the HCP range, the support-point
    range in each suit, and the shortest each suit can be. Read off a mask, so it
    is exact for that mask."""

    min_hcp: int
    max_hcp: int
    #: The fewest cards each suit holds.
    min_length: BySuit[int]
    #: The support points the hands hold with each suit as trump.
    sp: BySuit[Spread]
    #: The median HCP over the hand classes in the mask: the middle of the
    #: range, robust to a few outlying shapes that stretch its ends.
    mid_hcp: int = 0
    #: Every number of aces, and of kings, some hand in the mask holds. Sets, not
    #: ranges: a Blackwood answer of "none or all four" holds 0 or 4, never 2.
    aces: tuple[int, ...] = tuple(range(PER_RANK + 1))
    kings: tuple[int, ...] = tuple(range(PER_RANK + 1))
    #: For each count of aces and kings a hand in the mask holds, the fewest HCP
    #: its queens and jacks come to — the deck has 12. Lets a partnership count
    #: rule out a holding the deck cannot supply. A count not listed holds no
    #: such hand.
    qj_floors: tuple[QjFloor, ...] = ()


class Spread(NamedTuple):
    """The values a set of hands holds: the least, the most, and the median."""

    lo: int
    hi: int
    mid: int


class QjFloor(NamedTuple):
    """Hands with `aces` aces and `kings` kings hold at least `hcp` HCP in
    queens and jacks."""

    aces: int
    kings: int
    hcp: int
