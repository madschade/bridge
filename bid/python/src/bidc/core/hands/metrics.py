"""Metrics: the numbers measured on a hand that a constraint bounds — HCP, a
suit's length, support points for a trump suit.

One class per metric. Each says how to measure itself on a hand class
(`measure`), how a rule writes it (`label`), its short name in masks (`key`), and
how its bounds go into a `when` (`when`). A metric counted by suit holds its
suit, `Length("S")`; the others have one instance each, `HCP`.

The classes are defined in the order a term lists its bounds, which is the order
a rule's text and its `when` show them in. The metrics of where honours are
(`Top`, `Ak`, `SideAk`) come after these, in `honours.py`.
"""

from __future__ import annotations

from collections.abc import Callable, Sequence
from dataclasses import dataclass
from enum import Enum, auto
from itertools import count
from typing import ClassVar

from bridgetypes.ranks import Rank
from bridgetypes.suits import Suit
from bridgetypes.when import Limits, TrumpLimits, When

from .models import HandClass

_DEFINED = count()
_BY_WORD: dict[str, type[Metric]] = {}
_KINDS: dict[str, type[Metric]] = {}


class Argument(Enum):
    """What follows a metric's word in a rule, before its range."""

    #: Nothing: `hcp 12+`.
    NONE = auto()
    #: A suit: `top S 2+`.
    SUIT = auto()
    #: A trump suit, in brackets or else the rule set's: `sp(H) 6-9`, `sp 6-9`.
    TRUMP = auto()


@dataclass(frozen=True, slots=True)
class Metric:
    """A quantity of a hand that a `Range` bounds."""

    #: Its short name: its identity in hand-class masks, and what orders it
    #: among a term's quantities when factoring for export.
    key: ClassVar[str]
    #: Where it falls among the metrics: the order the classes are defined in.
    order: ClassVar[int]
    #: The words a rule writes it with. A suit's length is written with the
    #: suit's letter instead, `H 5+`, so `Length` has none.
    words: ClassVar[tuple[str, ...]] = ()
    argument: ClassVar[Argument] = Argument.NONE

    def __init_subclass__(cls) -> None:
        # Increasing, which is all the order needs: `slots=True` makes each
        # class twice, so a class takes two numbers. The second of the two is
        # the class that is kept, and the one each word is left naming.
        cls.order = next(_DEFINED)
        _KINDS[cls.__name__] = cls
        for word in cls.__dict__.get("words", ()):
            _BY_WORD[word] = cls

    @classmethod
    def named(cls, suit: str | None) -> Metric:
        """The metric a rule names with one of this class's words: in `suit`,
        for a metric counted in a suit."""
        return cls()

    @property
    def suit(self) -> str | None:
        """The suit it is counted in, for a metric counted per suit."""
        return None

    def sort_key(self) -> tuple[int, int]:
        """Its place in a term: by metric, then by suit."""
        return (self.order, -1 if self.suit is None else Suit(self.suit).order)

    def measure(self, hc: HandClass) -> int:
        raise NotImplementedError(f"{self} is not measured on a hand class")

    def label(self) -> str:
        """How a rule writes it, before its range: `hcp`, `S`, `sp(H)`."""
        return self.key

    @classmethod
    def when(cls, held: Sequence[tuple[Metric, Limits]]) -> When:
        """A term's bounds on this kind of metric, as a `when`: one for a
        whole-hand metric, one per suit for a metric counted by suit."""
        raise NotImplementedError(f"{cls.__name__} has no place in a `when`")

    @classmethod
    def read(cls, when: When) -> list[tuple[Metric, Limits]]:
        """The bounds on this kind of metric a `when` holds: what `when` wrote."""
        return []


def one(held: Sequence[tuple[Metric, Limits]]) -> Limits:
    """The bound of a metric a term holds once."""
    ((_, limits),) = held
    return limits


def one_trump(held: Sequence[tuple[Metric, Limits]]) -> TrumpLimits:
    """The bound for one trump suit. A `when` holds one trump suit per metric: a
    rule's own constraint names one, and two arise only by conjunction, which
    is never exported."""
    if len(held) > 1:
        raise ValueError(f"a term bounds {held[0][0].key} in two trump suits")
    ((metric, limits),) = held
    assert metric.suit is not None
    return TrumpLimits(trump=metric.suit, **limits)


def whole(metric: Metric, limits: Limits | None) -> list[tuple[Metric, Limits]]:
    """`one`, read back."""
    return [] if limits is None else [(metric, limits)]


def for_trump(
    make: Callable[[str], Metric], limits: TrumpLimits | None
) -> list[tuple[Metric, Limits]]:
    """`one_trump`, read back."""
    if limits is None:
        return []
    out = Limits()
    if (lo := limits.get("min")) is not None:
        out.update(Limits(min=lo))
    if (hi := limits.get("max")) is not None:
        out.update(Limits(max=hi))
    return [(make(limits["trump"]), out)]


def per_suit(
    make: Callable[[str], Metric], by: dict[str, Limits] | None
) -> list[tuple[Metric, Limits]]:
    """`by_suit`, read back."""
    return [(make(suit), limits) for suit, limits in (by or {}).items()]


def by_suit(held: Sequence[tuple[Metric, Limits]]) -> dict[str, Limits]:
    """The bounds of a metric counted by suit, keyed by suit."""
    out: dict[str, Limits] = {}
    for metric, limits in held:
        assert metric.suit is not None
        out[metric.suit] = limits
    return out


@dataclass(frozen=True, slots=True)
class Hcp(Metric):
    key = "hcp"
    words = ("hcp",)

    def measure(self, hc: HandClass) -> int:
        return hc.hcp

    @classmethod
    def when(cls, held: Sequence[tuple[Metric, Limits]]) -> When:
        return When(hcp=one(held))

    @classmethod
    def read(cls, when: When) -> list[tuple[Metric, Limits]]:
        return whole(HCP, when.get("hcp"))


@dataclass(frozen=True, slots=True)
class TotalPoints(Metric):
    """HCP plus a point for each card past four in a suit."""

    key = "tp"
    words = ("tp", "totalpoints")

    def measure(self, hc: HandClass) -> int:
        return hc.total_points()

    @classmethod
    def when(cls, held: Sequence[tuple[Metric, Limits]]) -> When:
        return When(totalPoints=one(held))

    @classmethod
    def read(cls, when: When) -> list[tuple[Metric, Limits]]:
        return whole(TOTAL_POINTS, when.get("totalPoints"))


@dataclass(frozen=True, slots=True)
class SupportPoints(Metric):
    """HCP plus shortness points, as dummy for `trump`."""

    trump: str
    key = "sp"
    words = ("sp", "supportpoints")
    argument = Argument.TRUMP

    @classmethod
    def named(cls, suit: str | None) -> Metric:
        assert suit is not None
        return cls(suit)

    @property
    def suit(self) -> str:
        return self.trump

    def measure(self, hc: HandClass) -> int:
        return hc.support_points(self.trump)

    def label(self) -> str:
        return f"sp({self.trump})"

    @classmethod
    def when(cls, held: Sequence[tuple[Metric, Limits]]) -> When:
        return When(supportPoints=one_trump(held))

    @classmethod
    def read(cls, when: When) -> list[tuple[Metric, Limits]]:
        return for_trump(SupportPoints, when.get("supportPoints"))


@dataclass(frozen=True, slots=True)
class RuleOf20(Metric):
    """HCP plus the lengths of the two longest suits."""

    key = "r20"
    words = ("r20", "ruleof20")

    def measure(self, hc: HandClass) -> int:
        return hc.rule_of_20()

    @classmethod
    def when(cls, held: Sequence[tuple[Metric, Limits]]) -> When:
        return When(ruleOf20=one(held))

    @classmethod
    def read(cls, when: When) -> list[tuple[Metric, Limits]]:
        return whole(RULE_OF_20, when.get("ruleOf20"))


@dataclass(frozen=True, slots=True)
class Length(Metric):
    """Cards held in one suit."""

    of: str
    key = "len"

    @property
    def suit(self) -> str:
        return self.of

    def measure(self, hc: HandClass) -> int:
        return hc.length(self.of)

    def label(self) -> str:
        return self.of

    @classmethod
    def when(cls, held: Sequence[tuple[Metric, Limits]]) -> When:
        return When(length=by_suit(held))

    @classmethod
    def read(cls, when: When) -> list[tuple[Metric, Limits]]:
        return per_suit(Length, when.get("length"))


@dataclass(frozen=True, slots=True)
class Shortness(Metric):
    """Cards in the shortest suit."""

    key = "short"
    words = ("short", "shortness")

    def measure(self, hc: HandClass) -> int:
        return hc.shortest

    @classmethod
    def when(cls, held: Sequence[tuple[Metric, Limits]]) -> When:
        return When(shortness=one(held))

    @classmethod
    def read(cls, when: When) -> list[tuple[Metric, Limits]]:
        return whole(SHORTNESS, when.get("shortness"))


@dataclass(frozen=True, slots=True)
class Doubletons(Metric):
    """How many suits are exactly two long: `balanced` allows at most one."""

    key = "dbl"
    words = ("doubletons",)

    def measure(self, hc: HandClass) -> int:
        return hc.doubletons

    def label(self) -> str:
        return "doubletons"

    @classmethod
    def when(cls, held: Sequence[tuple[Metric, Limits]]) -> When:
        return When(doubletons=one(held))

    @classmethod
    def read(cls, when: When) -> list[tuple[Metric, Limits]]:
        return whole(DOUBLETONS, when.get("doubletons"))


@dataclass(frozen=True, slots=True)
class Aces(Metric):
    key = "aces"
    words = ("aces",)

    def measure(self, hc: HandClass) -> int:
        return hc.aces

    @classmethod
    def when(cls, held: Sequence[tuple[Metric, Limits]]) -> When:
        return When(aces=one(held))

    @classmethod
    def read(cls, when: When) -> list[tuple[Metric, Limits]]:
        return whole(ACES, when.get("aces"))


@dataclass(frozen=True, slots=True)
class Kings(Metric):
    key = "kings"
    words = ("kings",)

    def measure(self, hc: HandClass) -> int:
        return hc.kings

    @classmethod
    def when(cls, held: Sequence[tuple[Metric, Limits]]) -> When:
        return When(kings=one(held))

    @classmethod
    def read(cls, when: When) -> list[tuple[Metric, Limits]]:
        return whole(KINGS, when.get("kings"))


@dataclass(frozen=True, slots=True)
class QueensJacks(Metric):
    """The HCP of the queens and jacks: what partnership counts read off a mask.
    No rule writes it."""

    key = "qj"

    def measure(self, hc: HandClass) -> int:
        return hc.hcp - Rank.ACE.hcp * hc.aces - Rank.KING.hcp * hc.kings


HCP: Metric = Hcp()
TOTAL_POINTS: Metric = TotalPoints()
RULE_OF_20: Metric = RuleOf20()
SHORTNESS: Metric = Shortness()
DOUBLETONS: Metric = Doubletons()
ACES: Metric = Aces()
KINGS: Metric = Kings()
QUEENS_JACKS: Metric = QueensJacks()


def metric_named(word: str) -> type[Metric] | None:
    """The metric a rule writes with `word`, if any."""
    return _BY_WORD.get(word)


def metric_words() -> tuple[str, ...]:
    """Every word a rule can write a metric with, for a hint."""
    return tuple(_BY_WORD)


def metric_kinds() -> tuple[type[Metric], ...]:
    """Every kind of metric, in the order they are defined."""
    return tuple(_KINDS.values())
