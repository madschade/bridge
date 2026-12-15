"""A hand, a position, and the call made there with what the system said
about it (`Choice`): what `bidder.System.choose` gives. Pure Python: no I/O.

A hand is thirteen `Card`s, and an auction the `Call`s made so far, from the
dealer. A position is the auction from its first bid: `1S/P`.
"""

from __future__ import annotations

from collections.abc import Iterable, Sequence
from dataclasses import dataclass
from typing import Required, TypedDict

from bridgetypes.by_suit import BySuit
from bridgetypes.calls import Call
from bridgetypes.cards import Card
from bridgetypes.deck import HAND_SIZE
from bridgetypes.ranks import Rank
from bridgetypes.suits import Suit
from bridgetypes.when import When

from .when import Facts, matches


@dataclass(frozen=True, slots=True)
class Hand:
    """Thirteen cards, and every fact a `when` reads from them."""

    cards: tuple[Card, ...]

    @classmethod
    def of(cls, cards: Iterable[Card]) -> Hand:
        """A hand of `cards`; a card given as its two letters is read as one."""
        held = tuple(Card(c) for c in cards)
        if len(held) != HAND_SIZE or len(set(held)) != HAND_SIZE:
            raise ValueError(f"a hand is {HAND_SIZE} distinct cards, given {held!r}")
        return cls(held)

    def holding(self, suit: Suit) -> tuple[Rank, ...]:
        """The ranks held in `suit`."""
        return tuple(c.rank for c in self.cards if c.suit is suit)

    @property
    def shape(self) -> BySuit[int]:
        return BySuit.each(lambda s: len(self.holding(s)))

    @property
    def facts(self) -> Facts:
        """Every count a `when` reads from this hand."""
        return Facts.of(self.cards)

    def meets(self, when: When) -> bool:
        """Does this hand meet `when`?"""
        return matches(self.facts, when)


def position(auction: Sequence[Call]) -> str:
    """The position after `auction`, as the auction from its first bid.

    Opening does not depend on how many players passed first, so leading
    passes are dropped.
    """
    first = next((i for i, c in enumerate(auction) if c.acts), len(auction))
    return "/".join(c.segment for c in auction[first:])


class _Said(TypedDict, total=False):
    why: str
    promises: list[str]
    convention: str


class ChoiceJson(_Said):
    """A `Choice` as a log writes it; what the system said is left out when empty."""

    call: Required[str]
    path: Required[str]
    found: Required[bool]


@dataclass(frozen=True, slots=True)
class Choice:
    """The call made, and what the system said about it."""

    call: Call
    #: The position the call was made at.
    path: str
    #: False when the system makes no call at this position, and the bidder
    #: passed for want of one.
    found: bool
    why: str = ""
    promises: tuple[str, ...] = ()
    convention: str | None = None

    def to_json(self) -> ChoiceJson:
        said = _Said()
        if self.why:
            said.update(_Said(why=self.why))
        if self.promises:
            said.update(_Said(promises=list(self.promises)))
        if self.convention:
            said.update(_Said(convention=self.convention))
        return ChoiceJson(call=self.call.segment, path=self.path, found=self.found, **said)
