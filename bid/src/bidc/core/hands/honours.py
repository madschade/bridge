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

from collections.abc import Iterable, Sequence
from dataclasses import dataclass
from enum import IntFlag
from functools import cache
from itertools import combinations
from typing import NamedTuple

from bridgetypes.by_suit import BySuit
from bridgetypes.ranks import POINT_RANKS, Rank
from bridgetypes.suits import Suit
from bridgetypes.when import Limits, When

from .masks import honours_strength, n_classes, universe
from .metrics import Metric, by_suit, one_trump
from .models import HandClass, Shape, Strength


class Held(IntFlag):
    """Which of its ace, king and queen one suit holds."""

    ACE = 1
    KING = 2
    QUEEN = 4


_HELD = {Rank.ACE: Held.ACE, Rank.KING: Held.KING, Rank.QUEEN: Held.QUEEN}

#: What each suit holds of its ace, king and queen. A refined class is a hand
#: class and one placement.
type Placement = BySuit[Held]


class _SuitHonours(NamedTuple):
    """One way a suit's honours can fall: what they come to, and which of the
    ace, king and queen they are."""

    strength: Strength
    held: Held


@cache
def _suit_options(length: int) -> tuple[_SuitHonours, ...]:
    """Every way the honours of a suit of `length` cards can fall."""
    out = {
        _SuitHonours(honours_strength(held), _held(held))
        for n in range(min(length, len(POINT_RANKS)) + 1)
        for held in combinations(POINT_RANKS, n)
    }
    return tuple(sorted(out))


def _held(ranks: Iterable[Rank]) -> Held:
    out = Held(0)
    for r in ranks:
        out |= _HELD.get(r, Held(0))
    return out


@cache
def _placements(shape: Shape) -> dict[Strength, tuple[Placement, ...]]:
    """For one shape: the placements of every hand of each strength. Built once
    per shape, the first time it is needed.

    Built a suit at a time, kept grouped by strength: each strength so far is
    added to each way the next suit's honours can fall, once, and its
    placements are extended by that suit's."""
    partial: dict[Strength, set[tuple[Held, ...]]] = {Strength(0, 0, 0): {()}}
    for length in shape:
        grown: dict[Strength, set[tuple[Held, ...]]] = {}
        for strength, held in partial.items():
            for suit in _suit_options(length):
                into = grown.setdefault(strength.plus(suit.strength), set())
                into.update((*h, suit.held) for h in held)
        partial = grown
    return {strength: tuple(sorted(map(_placement, held))) for strength, held in partial.items()}


def _placement(held: tuple[Held, ...]) -> Placement:
    c, d, h, s = held
    return BySuit(c, d, h, s)


def placements(hc: HandClass) -> tuple[Placement, ...]:
    """Every placement a hand of class `hc` can have: its refined classes."""
    return _placements(hc.shape)[hc.strength]


def _bits_of(mask: int, n: int) -> list[int]:
    """The indices set in `mask` (of `n` classes), ascending. Read off its bit
    string, not by clearing one bit at a time — each step of that copies the
    whole mask."""
    return [i for i, b in enumerate(_to_bits(mask, n)) if b == 49]


class _Split(NamedTuple):
    """A hand class split by placement: how many refined classes it makes, and
    what each suit holds in each, one byte per refined class."""

    classes: int
    by_suit: BySuit[bytes]


@cache
def _split(c: int) -> _Split:
    """Hand class `c`, split by placement."""
    kids = placements(universe()[c])
    clubs, diamonds, hearts, spades = (bytes(suit) for suit in zip(*kids, strict=True))
    return _Split(len(kids), BySuit(clubs, diamonds, hearts, spades))


def _from_bits(bits: bytes) -> int:
    """An int mask from one byte per class, `0` or `1`, class 0 first."""
    return int(bits[::-1], 2) if bits else 0


def _to_bits(mask: int, n: int) -> bytes:
    """One byte per class, `0` or `1`, class 0 first."""
    return format(mask, f"0{n}b").encode()[::-1] if n else b""


def _matching(of: Held, lo: int | None, hi: int | None) -> frozenset[Held]:
    """What a suit can hold for it to hold between `lo` and `hi` of the honours
    in `of`."""
    every = (Held(p) for p in range((Held.ACE | Held.KING | Held.QUEEN) + 1))
    return frozenset(
        h
        for h in every
        if (lo is None or (h & of).bit_count() >= lo) and (hi is None or (h & of).bit_count() <= hi)
    )


class Local:
    """The hands of one coarse mask, refined by where their top honours are."""

    def __init__(self, coarse: int) -> None:
        #: The coarse classes refined here, ascending, and how many refined
        #: classes each splits into.
        self.coarse = _bits_of(coarse, n_classes())
        splits = [_split(c) for c in self.coarse]
        self.counts = [sp.classes for sp in splits]
        #: What each suit holds in each refined class here, one byte per class.
        self.patterns = BySuit.each(lambda s: b"".join(sp.by_suit.of(s) for sp in splits))
        self.size = len(self.patterns.clubs)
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

    def _pattern_mask(self, suit: str, values: frozenset[Held]) -> int:
        key = (suit, values)
        hit = self._cache.get(key)
        if hit is None:
            table = bytes(49 if p in values else 48 for p in range(256))
            hit = _from_bits(self.patterns.of(suit).translate(table))
            self._cache[key] = hit
        return hit

    def top(self, suit: str, lo: int | None, hi: int | None) -> int:
        """Holding between `lo` and `hi` of the A, K, Q of `suit`."""
        return self._pattern_mask(suit, _matching(Held.ACE | Held.KING | Held.QUEEN, lo, hi))

    def ak(self, suit: str, lo: int | None, hi: int | None) -> int:
        """Holding between `lo` and `hi` of the A, K of `suit`."""
        return self._pattern_mask(suit, _matching(Held.ACE | Held.KING, lo, hi))

    def side_ak(self, trump: str, lo: int | None, hi: int | None) -> int:
        """Holding between `lo` and `hi` aces and kings outside `trump`."""
        others = [s for s in Suit if s != trump]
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
        suits = []
        for s in reversed(Suit):  # spades first, like the shape
            held = Held(self.patterns.of(s)[i])
            honours = "".join(r for r, bit in _HELD.items() if held & bit)
            if honours:
                suits.append(f"{s}:{honours}")
        return f"{universe()[c]} ({' '.join(suits) or 'no A/K/Q'})"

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
