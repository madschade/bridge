"""The hand universe.

Every proof obligation is evaluated exhaustively over a finite universe of hand
*classes*. A hand class is (shape, hcp, aces, kings):

    shape  an ordered 4-tuple (clubs, diamonds, hearts, spades) summing to 13
    hcp    0..37
    aces   0..4
    kings  0..4

Only the combinations some real hand has are in it: 13 clubs cannot hold 37 HCP,
four aces need four suits. There are 560 shapes, and 94,236 classes. That is
small enough to represent any predicate over hand space as an exact bitset
(a Python int), which makes every proof obligation a bitwise operation:

    satisfiable(c)      bits(c) != 0
    total(parent, kids) union(bits(k) for k in kids) == bits(parent)
    disjoint(a, b)      bits(a) & bits(b) == 0

When an obligation fails, `witnesses` gives the author concrete hand classes.
A class knows how many aces and kings it holds, not where they are: which suit
an honour sits in is still not modelled.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import cache
from itertools import combinations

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
    return len(universe())


@dataclass(frozen=True, slots=True)
class HandClass:
    """One point in the universe: a shape, an HCP count, and how many aces and
    kings make up part of it."""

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


#: Each honour: (HCP, is an ace, is a king).
_HONOURS = {"A": (4, 1, 0), "K": (3, 0, 1), "Q": (2, 0, 0), "J": (1, 0, 0)}


@cache
def _suit_holdings(length: int) -> frozenset[tuple[int, int, int]]:
    """The (hcp, aces, kings) a suit of `length` cards can hold: any set of its
    honours that fits in it."""
    out = set()
    for n in range(min(length, 4) + 1):
        for held in combinations("AKQJ", n):
            out.add(
                (
                    sum(_HONOURS[h][0] for h in held),
                    sum(_HONOURS[h][1] for h in held),
                    sum(_HONOURS[h][2] for h in held),
                )
            )
    return frozenset(out)


def _holdings(shape: tuple[int, int, int, int]) -> list[tuple[int, int, int]]:
    """Every (hcp, aces, kings) some hand of this shape holds, sorted."""
    states = {(0, 0, 0)}
    for length in shape:
        states = {
            (h + h2, a + a2, k + k2) for h, a, k in states for h2, a2, k2 in _suit_holdings(length)
        }
    return sorted(states)


@cache
def universe() -> tuple[HandClass, ...]:
    """Every hand class, in canonical index order: by shape, then HCP, aces and
    kings. Only the combinations a real hand of that shape can hold."""
    out: list[HandClass] = []
    for sh in shapes():
        for hcp, aces, kings in _holdings(sh):
            out.append(HandClass(sh, hcp, aces, kings))
    return tuple(out)


@cache
def _class_indices() -> dict[HandClass, int]:
    return {hc: i for i, hc in enumerate(universe())}


def class_index(hc: HandClass) -> int:
    """Where `hc` sits in the universe. A KeyError means no real hand is like it."""
    return _class_indices()[hc]


@cache
def _shape_hcp_classes() -> dict[tuple[tuple[int, int, int, int], int], int]:
    out: dict[tuple[tuple[int, int, int, int], int], int] = {}
    for i, hc in enumerate(universe()):
        key = (hc.shape, hc.hcp)
        out[key] = out.get(key, 0) | (1 << i)
    return out


def shape_hcp_mask(shape: tuple[int, int, int, int], hcp: int) -> int:
    """Every class of this shape and HCP, whatever its aces and kings."""
    return _shape_hcp_classes().get((shape, hcp), 0)


def class_at(index: int) -> HandClass:
    return universe()[index]


# --- masks by metric ---------------------------------------------------------
# A mask is built from one byte per class, `1` or `0`, turned into an int in one
# step. Setting bits one at a time copies the whole mask each time — quadratic
# over 94,236 classes — and computing a metric once per value it can take would
# walk the universe dozens of times.

_METRICS = {
    "hcp": lambda hc, arg: hc.hcp,
    "tp": lambda hc, arg: hc.total_points(),
    "r20": lambda hc, arg: hc.rule_of_20(),
    "short": lambda hc, arg: hc.shortest,
    "dbl": lambda hc, arg: hc.doubletons,
    "aces": lambda hc, arg: hc.aces,
    "kings": lambda hc, arg: hc.kings,
    "len": lambda hc, arg: hc.length(arg),
    "sp": lambda hc, arg: hc.support_points(arg),
    "qj": lambda hc, arg: hc.hcp - 4 * hc.aces - 3 * hc.kings,
}


@cache
def metric_bytes(metric: str, arg: str = "") -> bytes:
    """Each class's value of one metric, one byte per class, in universe order.
    Computed once per metric: a single pass over the universe."""
    get = _METRICS[metric]
    return bytes(get(hc, arg) for hc in universe())


def mask_where(flags: bytes) -> int:
    """The mask of the classes whose byte in `flags` is `1` (ASCII 49)."""
    return int(flags[::-1], 2) if flags else 0


@cache
def metric_mask(metric: str, lo: int | None, hi: int | None, arg: str = "") -> int:
    """Every class whose value of `metric` is between `lo` and `hi`."""
    table = bytes(
        49 if (lo is None or v >= lo) and (hi is None or v <= hi) else 48 for v in range(256)
    )
    return mask_where(metric_bytes(metric, arg).translate(table))


@cache
def full_mask() -> int:
    """Bitset with every hand class set."""
    return (1 << n_classes()) - 1


@cache
def hcp_ceiling_mask(max_hcp: int) -> int:
    """Bitset of every hand class with at most `max_hcp` high-card points."""
    return metric_mask("hcp", None, max_hcp)


@cache
def honour_ceiling_mask(max_aces: int, max_kings: int) -> int:
    """Bitset of every hand class with at most `max_aces` aces and `max_kings` kings."""
    return metric_mask("aces", None, max_aces) & metric_mask("kings", None, max_kings)


def min_honours(mask: int) -> tuple[int, int]:
    """The fewest aces, and the fewest kings, any hand in `mask` holds (0 for an
    empty mask)."""
    if not mask:
        return 0, 0
    aces = next(n for n in range(5) if mask & ace_value_mask(n))
    kings = next(n for n in range(5) if mask & king_value_mask(n))
    return aces, kings


@cache
def hcp_value_mask(hcp: int) -> int:
    """Bitset of every hand class with exactly `hcp` high-card points."""
    return metric_mask("hcp", hcp, hcp)


@cache
def length_mask(suit: str, length: int) -> int:
    """Bitset of every hand class with exactly `length` cards in `suit`."""
    return metric_mask("len", length, length, suit)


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


#: Support points run from 0 to 37 HCP plus 15 for two voids and a singleton.
SP_VALUES = 53


@cache
def sp_value_mask(trump: str, value: int) -> int:
    """Bitset of every hand class with exactly `value` support points in `trump`."""
    return metric_mask("sp", value, value, trump)


@cache
def ace_value_mask(n: int) -> int:
    """Bitset of every hand class holding exactly `n` aces."""
    return metric_mask("aces", n, n)


@cache
def king_value_mask(n: int) -> int:
    """Bitset of every hand class holding exactly `n` kings."""
    return metric_mask("kings", n, n)


#: Queens and jacks: 2 + 1 in each suit.
QJ_VALUES = 13


@cache
def qj_value_mask(v: int) -> int:
    """Bitset of every hand class whose queens and jacks come to `v` HCP."""
    return metric_mask("qj", v, v)


def _qj_floors(mask: int) -> tuple[tuple[tuple[int, int], int], ...]:
    out = []
    for a in range(5):
        with_aces = mask & ace_value_mask(a)
        if not with_aces:
            continue
        for k in range(5):
            held = with_aces & king_value_mask(k)
            if held:
                out.append(((a, k), next(v for v in range(QJ_VALUES) if held & qj_value_mask(v))))
    return tuple(out)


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
    aces = tuple(n for n in range(5) if mask & ace_value_mask(n))
    kings = tuple(n for n in range(5) if mask & king_value_mask(n))
    return Bounds(
        present[0],
        present[-1],
        lengths,
        tuple(sp),
        _median(hcp_counts),
        aces,
        kings,
        _qj_floors(mask),
    )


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
