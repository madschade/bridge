"""Does a hand meet a `when`: the facts and valuations a `when` reads from
thirteen cards, and the check itself.

In: a `Facts` (`Facts.of` thirteen cards) and a `When` as `bidc` writes it
(`bridgetypes.when`), checked by `read`. Out: whether the hand meets it
(`matches`).

It is the twin of `matches` in `ts/runtime.ts`, rule for rule;
`python -m bidreader.runtime --check` holds the two to the same answers.
"""

from __future__ import annotations

from collections.abc import Iterable
from dataclasses import dataclass

from bridgetypes.by_suit import BySuit
from bridgetypes.cards import Card
from bridgetypes.ranks import Rank
from bridgetypes.suits import Suit
from bridgetypes.when import KEYS, Limits, LongerThan, TrumpLimits, When

#: The honours `top` counts: ace, king and queen.
TOP = frozenset({Rank.ACE, Rank.KING, Rank.QUEEN})
#: The honours `ak` and `sideAk` count.
AK = frozenset({Rank.ACE, Rank.KING})
#: Dummy's points for a void, a singleton and a doubleton outside trumps, by how
#: many trumps: four or more, and three. Two or fewer count none.
SHORTNESS_FOUR_TRUMPS = (5, 3, 1)
SHORTNESS_THREE_TRUMPS = (3, 2, 1)
#: Cards in a suit past which each card is a length point.
LENGTH_POINTS_FROM = 4


@dataclass(frozen=True, slots=True)
class Facts:
    """Every count a `when` reads from a hand."""

    hcp: int
    length: BySuit[int]
    aces: int
    kings: int
    #: Per suit, how many of its ace, king and queen.
    top: BySuit[int]
    #: Per suit, how many of its ace and king.
    ak: BySuit[int]

    @classmethod
    def of(cls, cards: Iterable[Card]) -> Facts:
        held = tuple(cards)
        ranks = [c.rank for c in held]

        def count(s: Suit, of: frozenset[Rank] | None = None) -> int:
            return sum(1 for c in held if c.suit is s and (of is None or c.rank in of))

        return cls(
            hcp=sum(r.hcp for r in ranks),
            length=BySuit.each(count),
            aces=ranks.count(Rank.ACE),
            kings=ranks.count(Rank.KING),
            top=BySuit.each(lambda s: count(s, TOP)),
            ak=BySuit.each(lambda s: count(s, AK)),
        )

    @property
    def shortest(self) -> int:
        """Cards in the shortest suit."""
        return min(self.length)

    @property
    def doubletons(self) -> int:
        """How many suits are exactly two long."""
        return sum(1 for n in self.length if n == 2)

    @property
    def length_points(self) -> int:
        """A point for each card past four in a suit."""
        return sum(max(n - LENGTH_POINTS_FROM, 0) for n in self.length)

    @property
    def total_points(self) -> int:
        """HCP plus length points."""
        return self.hcp + self.length_points

    def short_suit_points(self, trump: Suit) -> int:
        """Dummy's points for shortness, by how many trumps it holds."""
        trumps = self.length.of(trump)
        if trumps <= 2:
            return 0
        scale = SHORTNESS_FOUR_TRUMPS if trumps >= 4 else SHORTNESS_THREE_TRUMPS
        return sum(scale[n] for n in self.length if n <= 2)

    def support_points(self, trump: Suit) -> int:
        """HCP plus short-suit points for `trump`."""
        return self.hcp + self.short_suit_points(trump)

    @property
    def rule_of_20(self) -> int:
        """HCP plus the lengths of the two longest suits."""
        a, b, *_ = sorted(self.length, reverse=True)
        return self.hcp + a + b

    @property
    def queens_jacks(self) -> int:
        """The HCP of the queens and jacks."""
        return self.hcp - Rank.ACE.hcp * self.aces - Rank.KING.hcp * self.kings

    def side_ak(self, trump: Suit) -> int:
        """Aces and kings outside `trump`."""
        return sum(n for s, n in self.ak.items() if s is not trump)


def read(when: When) -> When:
    """`when`, refused if it or any case in it holds a key a `When` cannot."""
    if unknown := when.keys() - KEYS:
        raise ValueError(f"unknown `when` key(s) {sorted(unknown)}")
    for w in (*when.get("anyOf", []), *when.get("allOf", [])):
        read(w)
    return when


def _within(n: int, r: Limits | None) -> bool:
    if r is None:
        return True
    lo, hi = r.get("min"), r.get("max")
    return (lo is None or n >= lo) and (hi is None or n <= hi)


def _within_by_suit(counts: BySuit[int], by: dict[str, Limits] | None) -> bool:
    return by is None or all(_within(counts.of(s), by.get(s)) for s in Suit)


def _trump(r: TrumpLimits) -> Suit:
    return Suit(r["trump"])


def _longer(f: Facts, x: LongerThan) -> bool:
    a, b = f.length.of(x["longer"]), f.length.of(x["shorter"])
    return a >= b if x.get("orEqual") else a > b


def matches(f: Facts, when: When) -> bool:
    """Does a hand with facts `f` meet `when`?"""
    support, side = when.get("supportPoints"), when.get("sideAk")
    any_of = when.get("anyOf")
    return (
        _within(f.hcp, when.get("hcp"))
        and _within(f.total_points, when.get("totalPoints"))
        and (support is None or _within(f.support_points(_trump(support)), support))
        and _within(f.rule_of_20, when.get("ruleOf20"))
        and _within_by_suit(f.length, when.get("length"))
        and _within(f.shortest, when.get("shortness"))
        and _within(f.doubletons, when.get("doubletons"))
        and _within(f.aces, when.get("aces"))
        and _within(f.kings, when.get("kings"))
        and _within(f.queens_jacks, when.get("qj"))
        and _within_by_suit(f.top, when.get("top"))
        and _within_by_suit(f.ak, when.get("ak"))
        and (side is None or _within(f.side_ak(_trump(side)), side))
        and all(_longer(f, x) for x in when.get("longer", []))
        and (any_of is None or any(matches(f, w) for w in any_of))
        and all(matches(f, w) for w in when.get("allOf", []))
    )
