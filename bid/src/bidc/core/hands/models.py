"""`HandClass`: a hand reduced to what the compiler checks — its shape, its HCP,
and how many aces and kings it holds. `Bounds`: what a set of hand classes is
known to hold.

Also the suit order every shape uses, clubs first (`SUITS`), and the HCP range.
"""

from __future__ import annotations

from dataclasses import dataclass

SUITS: tuple[str, str, str, str] = ("C", "D", "H", "S")
STRAINS: tuple[str, str, str, str, str] = ("C", "D", "H", "S", "N")

#: Suit index within a shape tuple.
SUIT_INDEX = {s: i for i, s in enumerate(SUITS)}

MAX_HCP = 37
HCP_VALUES = MAX_HCP + 1  # 0..37 inclusive


@dataclass(frozen=True, slots=True)
class HandClass:
    """A shape, an HCP count, and how many aces and kings the hand holds."""

    shape: tuple[int, int, int, int]
    hcp: int
    aces: int = 0
    kings: int = 0

    def length(self, suit: str) -> int:
        return self.shape[SUIT_INDEX[suit]]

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
        ti = SUIT_INDEX[trump]
        trumps = self.shape[ti]
        if trumps <= 2:
            return 0
        scale = (5, 3, 1) if trumps >= 4 else (3, 2, 1)
        pts = 0
        for i, n in enumerate(self.shape):
            if i == ti:
                continue
            pts += scale[n] if n <= 2 else 0
        return pts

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
    min_length: tuple[tuple[str, int], ...]
    #: (suit, min, max, median) support points with that suit as trump.
    sp: tuple[tuple[str, int, int, int], ...]
    #: The median HCP over the hand classes in the mask: the middle of the
    #: range, robust to a few outlying shapes that stretch its ends.
    mid_hcp: int = 0
    #: Every number of aces, and of kings, some hand in the mask holds. Sets, not
    #: ranges: a Blackwood answer of "none or all four" holds 0 or 4, never 2.
    aces: tuple[int, ...] = (0, 1, 2, 3, 4)
    kings: tuple[int, ...] = (0, 1, 2, 3, 4)
    #: For each (aces, kings) a hand in the mask holds, the fewest HCP its
    #: queens and jacks come to — the deck has 12. Lets a partnership count rule
    #: out a holding the deck cannot supply. Missing pairs hold no such hand.
    qj_floors: tuple[tuple[tuple[int, int], int], ...] = ()

    def qj_floor(self, aces: int, kings: int) -> int | None:
        return dict(self.qj_floors).get((aces, kings))

    def length(self, suit: str) -> int:
        return dict(self.min_length)[suit]

    def sp_range(self, trump: str) -> tuple[int, int]:
        return next((lo, hi) for s, lo, hi, _ in self.sp if s == trump)

    def sp_mid(self, trump: str) -> int:
        return next(mid for s, _, _, mid in self.sp if s == trump)
