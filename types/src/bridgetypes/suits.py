"""Suits, and strains: the four suits and notrump."""

from __future__ import annotations

from enum import StrEnum


class Letter(StrEnum):
    """A `StrEnum` indistinguishable from its letter in every output: `str`,
    formatting, JSON and `repr` all give the letter, so a key or id built from
    a typed value is the same as one built from the plain string."""

    def __repr__(self) -> str:
        return repr(self.value)


class Suit(Letter):
    """A suit. Members are listed lowest first: clubs to spades."""

    CLUBS = "C"
    DIAMONDS = "D"
    HEARTS = "H"
    SPADES = "S"

    @property
    def order(self) -> int:
        """Rank among the suits: clubs 0 to spades 3."""
        return _SUIT_ORDER[self]

    @property
    def symbol(self) -> str:
        """`♠`."""
        return _SYMBOL[self]

    @property
    def word(self) -> str:
        """`spades`, as a sentence names the suit."""
        return _WORD[self]

    @property
    def strain(self) -> Strain:
        return Strain(self.value)


class Strain(Letter):
    """What a bid names: a suit, or notrump. Members are listed lowest first:
    clubs, diamonds, hearts, spades, notrump."""

    CLUBS = "C"
    DIAMONDS = "D"
    HEARTS = "H"
    SPADES = "S"
    NOTRUMP = "N"

    @property
    def order(self) -> int:
        """Rank among strains at one level: clubs 0 to notrump 4."""
        return _ORDER[self]

    @property
    def symbol(self) -> str:
        """`♠`, or `NT` for notrump: how a bid is displayed after its level."""
        return "NT" if self is Strain.NOTRUMP else Suit(self.value).symbol

    @property
    def suit(self) -> Suit | None:
        """The suit this strain names; None for notrump."""
        return None if self is Strain.NOTRUMP else Suit(self.value)


_SYMBOL = {Suit.CLUBS: "♣", Suit.DIAMONDS: "♦", Suit.HEARTS: "♥", Suit.SPADES: "♠"}
_WORD = {
    Suit.CLUBS: "clubs",
    Suit.DIAMONDS: "diamonds",
    Suit.HEARTS: "hearts",
    Suit.SPADES: "spades",
}
_ORDER = {s: i for i, s in enumerate(Strain)}
_SUIT_ORDER = {s: i for i, s in enumerate(Suit)}
