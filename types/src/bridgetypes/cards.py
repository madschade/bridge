"""`Card`: a suit and a rank, written as two letters, suit first: `SA`, `HT`, `C2`."""

from __future__ import annotations

from .ranks import Rank
from .suits import Suit


class Card(str):
    """A card. It is its two letters — equal to them, hashed like them, and
    written as them in JSON — so reading one from a file or a log is
    `Card(text)`, and making one changes no output."""

    __slots__ = ()

    def __new__(cls, text: str) -> Card:
        if len(text) != 2 or text[0] not in _SUIT or text[1] not in _RANK:
            raise ValueError(f"not a card: {text!r}")
        return super().__new__(cls, text)

    @classmethod
    def of(cls, suit: Suit, rank: Rank) -> Card:
        return cls(suit + rank)

    # Read in the inner loop of play, so each is a lookup on the card's letters.

    @property
    def suit(self) -> Suit:
        return _SUIT[self[0]]

    @property
    def rank(self) -> Rank:
        return _RANK[self[1]]

    @property
    def order(self) -> tuple[int, int]:
        """Where it sorts: by suit, clubs first, then by rank, two first."""
        return _ORDER[self]


_SUIT = {s.value: s for s in Suit}
_RANK = {r.value: r for r in Rank}

#: Every card, clubs to spades and two to ace within a suit.
DECK: tuple[Card, ...] = tuple(Card.of(s, r) for s in Suit for r in Rank)
_ORDER = {c: (c.suit.order, c.rank.order) for c in DECK}
