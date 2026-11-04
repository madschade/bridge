"""The refined universe: hand classes split by which of the ace, king and queen
each suit holds, for a position whose rules ask where an honour is.

A `Local` is made from the hand classes that can reach one position, and splits
each by its honour placements. `lift` turns a mask of hand classes into their
refined classes; `project` turns a refined mask back into the hand classes with
a class in it. What a call shows at such a position is projected back, so later
positions see every hand class it could have come from: never fewer hands,
sometimes more.

Splitting the whole universe this way would give 2,119,680 classes. A position
is usually reached by a few thousand hand classes, so a `Local` stays small.

Also the metrics of where honours are, measured over a `Local` (`Placed`):
`Top`, `Ak` and `SideAk`.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from functools import cache
from itertools import combinations

from bridgetypes.when import Limits, When

from .masks import n_classes, universe
from .metrics import Metric, by_suit, one_trump
from .models import SUITS, HandClass

#: Bits of a suit's honour pattern: which of A, K, Q it holds.
ACE, KING, QUEEN = 1, 2, 4

_HCP = {"A": 4, "K": 3, "Q": 2, "J": 1}
_BIT = {"A": ACE, "K": KING, "Q": QUEEN, "J": 0}


@cache
def _suit_options(length: int) -> tuple[tuple[int, int, int, int], ...]:
    """(hcp, aces, kings, pattern) for every set of honours a suit of `length` holds."""
    out = set()
    for n in range(min(length, 4) + 1):
        for held in combinations("AKQJ", n):
            out.add(
                (
                    sum(_HCP[h] for h in held),
                    int("A" in held),
                    int("K" in held),
                    sum(_BIT[h] for h in held),
                )
            )
    return tuple(sorted(out))


@cache
def _children_by_shape(
    shape: tuple[int, int, int, int],
) -> dict[tuple[int, int, int], tuple[tuple[int, int, int, int], ...]]:
    """For one shape: the honour patterns (C, D, H, S) of every hand with each
    (hcp, aces, kings). Built once per shape, the first time it is needed."""
    states: list[tuple[int, int, int, tuple[int, ...]]] = [(0, 0, 0, ())]
    for length in shape:
        states = [
            (h + h2, a + a2, k + k2, (*ps, p))
            for h, a, k, ps in states
            for h2, a2, k2, p in _suit_options(length)
        ]
    out: dict[tuple[int, int, int], set[tuple[int, int, int, int]]] = {}
    for h, a, k, ps in states:
        out.setdefault((h, a, k), set()).add(ps)  # type: ignore[arg-type]
    return {key: tuple(sorted(v)) for key, v in out.items()}


def children(hc: HandClass) -> tuple[tuple[int, int, int, int], ...]:
    """The honour patterns, per suit (C, D, H, S), a hand of class `hc` can hold."""
    return _children_by_shape(hc.shape)[(hc.hcp, hc.aces, hc.kings)]


def _bits_of(mask: int, n: int) -> list[int]:
    """The indices set in `mask` (of `n` classes), ascending. Read off its bit
    string, not by clearing one bit at a time — each step of that copies the
    whole mask."""
    return [i for i, b in enumerate(_to_bits(mask, n)) if b == 49]


@cache
def _class_patterns(c: int) -> tuple[int, bytes, bytes, bytes, bytes]:
    """Coarse class `c`: how many refined classes it splits into, and their
    honour patterns per suit (C, D, H, S), as bytes ready to join."""
    kids = children(universe()[c])
    return (len(kids), *(bytes(ps[s] for ps in kids) for s in range(4)))  # type: ignore[return-value]


def _from_bits(bits: bytes) -> int:
    """An int mask from one byte per class, `0` or `1`, class 0 first."""
    return int(bits[::-1], 2) if bits else 0


def _to_bits(mask: int, n: int) -> bytes:
    """One byte per class, `0` or `1`, class 0 first."""
    return format(mask, f"0{n}b").encode()[::-1] if n else b""


def _count(pattern: int, bits: int) -> int:
    return bin(pattern & bits).count("1")


def _matching(bits: int, lo: int | None, hi: int | None) -> frozenset[int]:
    """Honour patterns holding between `lo` and `hi` of the honours in `bits`."""
    return frozenset(
        p
        for p in range(8)
        if (lo is None or _count(p, bits) >= lo) and (hi is None or _count(p, bits) <= hi)
    )


class Local:
    """The hands of one coarse mask, refined by where their top honours are."""

    def __init__(self, coarse: int) -> None:
        #: The coarse classes refined here, ascending, and how many refined
        #: classes each splits into.
        self.coarse = _bits_of(coarse, n_classes())
        per = [_class_patterns(c) for c in self.coarse]
        self.counts = [p[0] for p in per]
        suits = [p[1:] for p in per]
        self.patterns = tuple(b"".join(q[s] for q in suits) for s in range(4))
        self.size = len(self.patterns[0])
        self._cache: dict[object, int] = {}

    # -- moving between universes --

    def lift(self, mask: int) -> int:
        """The refined classes here whose coarse class is in `mask`."""
        coarse_bits = _to_bits(mask, n_classes())
        out = b"".join(
            coarse_bits[c : c + 1] * n for c, n in zip(self.coarse, self.counts, strict=True)
        )
        return _from_bits(out)

    def project(self, mask: int) -> int:
        """The coarse classes with a refined class in `mask`."""
        bits = _to_bits(mask, self.size)
        out = 0
        pos = 0
        for c, n in zip(self.coarse, self.counts, strict=True):
            if b"1" in bits[pos : pos + n]:
                out |= 1 << c
            pos += n
        return out

    # -- the honour atoms --

    def _pattern_mask(self, suit: str, values: frozenset[int]) -> int:
        key = (suit, values)
        hit = self._cache.get(key)
        if hit is None:
            table = bytes(49 if p in values else 48 for p in range(256))
            hit = _from_bits(self.patterns[SUITS.index(suit)].translate(table))
            self._cache[key] = hit
        return hit

    def top(self, suit: str, lo: int | None, hi: int | None) -> int:
        """Holding between `lo` and `hi` of the A, K, Q of `suit`."""
        return self._pattern_mask(suit, _matching(ACE | KING | QUEEN, lo, hi))

    def ak(self, suit: str, lo: int | None, hi: int | None) -> int:
        """Holding between `lo` and `hi` of the A, K of `suit`."""
        return self._pattern_mask(suit, _matching(ACE | KING, lo, hi))

    def side_ak(self, trump: str, lo: int | None, hi: int | None) -> int:
        """Holding between `lo` and `hi` aces and kings outside `trump`."""
        others = [s for s in SUITS if s != trump]
        out = 0
        for a in range(3):
            for b in range(3):
                for c in range(3):
                    total = a + b + c
                    if (lo is not None and total < lo) or (hi is not None and total > hi):
                        continue
                    out |= (
                        self.ak(others[0], a, a)
                        & self.ak(others[1], b, b)
                        & self.ak(others[2], c, c)
                    )
        return out

    # -- diagnostics --

    def describe(self, i: int) -> str:
        """A refined class as text: its coarse class, then the honours each suit holds."""
        pos, k = 0, 0
        while i >= pos + self.counts[k]:
            pos += self.counts[k]
            k += 1
        c = self.coarse[k]
        held = []
        for s in reversed(SUITS):  # spades first, like the shape
            p = self.patterns[SUITS.index(s)][i]
            honours = "".join(h for h, bit in (("A", ACE), ("K", KING), ("Q", QUEEN)) if p & bit)
            if honours:
                held.append(f"{s}:{honours}")
        return f"{universe()[c]} ({' '.join(held) or 'no A/K/Q'})"

    def witnesses(self, mask: int, limit: int = 3) -> list[str]:
        """Up to `limit` refined classes in `mask`, described."""
        return [self.describe(i) for i in _bits_of(mask, self.size)[:limit]]


# --- Placed metrics ----------------------------------------------------------


@dataclass(frozen=True, slots=True)
class Placed(Metric):
    """A metric of where honours are: measured over a `Local`, not on a hand
    class."""

    def local_mask(self, local: Local, lo: int | None, hi: int | None) -> int:
        raise NotImplementedError


@dataclass(frozen=True, slots=True)
class Top(Placed):
    """How many of the ace, king and queen of one suit."""

    of: str
    key = "top"

    @property
    def suit(self) -> str:
        return self.of

    def label(self) -> str:
        return f"top {self.of}"

    @classmethod
    def when(cls, held: Sequence[tuple[Metric, Limits]]) -> When:
        return When(top=by_suit(held))

    def local_mask(self, local: Local, lo: int | None, hi: int | None) -> int:
        return local.top(self.of, lo, hi)


@dataclass(frozen=True, slots=True)
class Ak(Placed):
    """How many of the ace and king of one suit: a control, a feature."""

    of: str
    key = "ak"

    @property
    def suit(self) -> str:
        return self.of

    def label(self) -> str:
        return f"ak {self.of}"

    @classmethod
    def when(cls, held: Sequence[tuple[Metric, Limits]]) -> When:
        return When(ak=by_suit(held))

    def local_mask(self, local: Local, lo: int | None, hi: int | None) -> int:
        return local.ak(self.of, lo, hi)


@dataclass(frozen=True, slots=True)
class SideAk(Placed):
    """Aces and kings outside `trump`."""

    trump: str
    key = "sideak"

    @property
    def suit(self) -> str:
        return self.trump

    def label(self) -> str:
        return f"side-ak({self.trump})"

    @classmethod
    def when(cls, held: Sequence[tuple[Metric, Limits]]) -> When:
        return When(sideAk=one_trump(held))

    def local_mask(self, local: Local, lo: int | None, hi: int | None) -> int:
        return local.side_ak(self.trump, lo, hi)
