"""The hand universe.

Every proof obligation is evaluated exhaustively over a finite universe of hand
*classes*. A hand class is the pair (shape, hcp):

    shape  an ordered 4-tuple (clubs, diamonds, hearts, spades) summing to 13
    hcp    0..37

There are C(16,3) = 560 shapes and 38 HCP values, so 21,280 classes. That is
small enough to represent any predicate over hand space as an exact bitset
(a Python int), which makes every proof obligation a bitwise operation:

    satisfiable(c)      bits(c) != 0
    total(parent, kids) union(bits(k) for k in kids) == bits(parent)
    disjoint(a, b)      bits(a) & bits(b) == 0

When an obligation fails, `witnesses` gives the author concrete hand classes.
A class carries no honour placement.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import cache

SUITS: tuple[str, str, str, str] = ("C", "D", "H", "S")
STRAINS: tuple[str, str, str, str, str] = ("C", "D", "H", "S", "N")

#: Suit index within a shape tuple.
SUIT_INDEX = {s: i for i, s in enumerate(SUITS)}

MAX_HCP = 37
HCP_VALUES = MAX_HCP + 1  # 0..37 inclusive


@cache
def shapes() -> tuple[tuple[int, int, int, int], ...]:
    """Every ordered (C, D, H, S) length tuple summing to 13.

    Ordered, not sorted: (5,3,3,2) and (2,3,3,5) are different hands and a
    constraint like "5+ hearts" must distinguish them. 560 of them.
    """
    out: list[tuple[int, int, int, int]] = []
    for c in range(14):
        for d in range(14 - c):
            for h in range(14 - c - d):
                out.append((c, d, h, 13 - c - d - h))
    return tuple(out)


@cache
def shape_index() -> dict[tuple[int, int, int, int], int]:
    return {sh: i for i, sh in enumerate(shapes())}


def n_shapes() -> int:
    return len(shapes())


def n_classes() -> int:
    return n_shapes() * HCP_VALUES


@dataclass(frozen=True, slots=True)
class HandClass:
    """One point in the universe: a shape plus an HCP count."""

    shape: tuple[int, int, int, int]
    hcp: int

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
        return f"{lens} {self.hcp}hcp"


@cache
def universe() -> tuple[HandClass, ...]:
    """Every hand class, in canonical index order."""
    out: list[HandClass] = []
    for sh in shapes():
        for hcp in range(HCP_VALUES):
            out.append(HandClass(sh, hcp))
    return tuple(out)


def class_index(hc: HandClass) -> int:
    return shape_index()[hc.shape] * HCP_VALUES + hc.hcp


def class_at(index: int) -> HandClass:
    return universe()[index]


@cache
def full_mask() -> int:
    """Bitset with every hand class set."""
    return (1 << n_classes()) - 1


@cache
def hcp_ceiling_mask(max_hcp: int) -> int:
    """Bitset of every hand class with at most `max_hcp` high-card points."""
    bits = 0
    for i, hc in enumerate(universe()):
        if hc.hcp <= max_hcp:
            bits |= 1 << i
    return bits


@cache
def hcp_value_mask(hcp: int) -> int:
    """Bitset of every hand class with exactly `hcp` high-card points."""
    bits = 0
    for i, hc in enumerate(universe()):
        if hc.hcp == hcp:
            bits |= 1 << i
    return bits


@cache
def length_mask(suit: str, length: int) -> int:
    """Bitset of every hand class with exactly `length` cards in `suit`."""
    bits = 0
    for i, hc in enumerate(universe()):
        if hc.length(suit) == length:
            bits |= 1 << i
    return bits


@cache
def min_hcp(mask: int) -> int:
    """The fewest HCP any hand in `mask` holds (0 for an empty mask). Exact, where
    a constraint's own `min_hcp` reads only its stated floors: a promise of "5+"
    whose shape and other limits leave no hand under 9 has a floor of 9 here."""
    for v in range(HCP_VALUES):
        if mask & hcp_value_mask(v):
            return v
    return 0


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

    def length(self, suit: str) -> int:
        return dict(self.min_length)[suit]

    def sp_range(self, trump: str) -> tuple[int, int]:
        return next((lo, hi) for s, lo, hi, _ in self.sp if s == trump)

    def sp_mid(self, trump: str) -> int:
        return next(mid for s, _, _, mid in self.sp if s == trump)


#: Support points run from 0 to 37 HCP plus 15 for two voids and a singleton.
SP_VALUES = 53


@cache
def sp_value_mask(trump: str, value: int) -> int:
    """Bitset of every hand class with exactly `value` support points in `trump`."""
    bits = 0
    for i, hc in enumerate(universe()):
        if hc.support_points(trump) == value:
            bits |= 1 << i
    return bits


@cache
def bounds(mask: int) -> Bounds:
    """The bounds of a non-empty mask, by testing it against the value masks."""
    if mask == 0:
        raise ValueError("bounds of an empty hand set")
    hcp_counts = [(mask & hcp_value_mask(v)).bit_count() for v in range(HCP_VALUES)]
    present = [v for v, n in enumerate(hcp_counts) if n]
    lengths = tuple((s, next(n for n in range(14) if mask & length_mask(s, n))) for s in SUITS)
    sp = []
    for s in SUITS:
        counts = [(mask & sp_value_mask(s, v)).bit_count() for v in range(SP_VALUES)]
        values = [v for v, n in enumerate(counts) if n]
        sp.append((s, values[0], values[-1], _median(counts)))
    return Bounds(present[0], present[-1], lengths, tuple(sp), _median(hcp_counts))


def _median(counts: list[int]) -> int:
    """The value at which half the hand classes, counted by value, lie below."""
    half, seen = sum(counts) / 2, 0
    for v, n in enumerate(counts):
        seen += n
        if seen >= half:
            return v
    return len(counts) - 1


def popcount(mask: int) -> int:
    return mask.bit_count()


def witnesses(mask: int, limit: int = 4) -> list[HandClass]:
    """Up to `limit` concrete hand classes in a mask, for diagnostics.

    Biased toward realistic hands (balanced-ish, 8-20 HCP) so the example in
    an error message is one an author recognises rather than a 13-0-0-0 freak.
    """
    if mask == 0:
        return []
    found: list[HandClass] = []
    fallback: list[HandClass] = []
    for i, hc in enumerate(universe()):
        if not (mask >> i) & 1:
            continue
        if hc.shortest >= 1 and 6 <= hc.hcp <= 21 and hc.longest <= 7:
            found.append(hc)
            if len(found) >= limit:
                return found
        elif len(fallback) < limit:
            fallback.append(hc)
    return (found + fallback)[:limit]
