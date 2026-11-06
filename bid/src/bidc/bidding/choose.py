"""Choosing a call: a hand, the options at a position, and the one that fits.

Every bidder decides through `pick`, whatever it reads its options from, so two
bidders over the same system cannot disagree. Pure Python: no SQLite, no I/O.

A hand is thirteen `Card`s, and an auction the `Call`s made so far, from the
dealer. A position is the exported path the auction reaches: `1S/P`.
"""

from __future__ import annotations

from collections.abc import Iterable, Sequence
from dataclasses import dataclass
from typing import Required, TypedDict

from bidc.core.hands.constraints.constraint import Constraint
from bidc.core.hands.honours import TOP, Placement
from bidc.core.hands.models import HandClass, Shape
from bridgetypes.auction import Auction
from bridgetypes.by_suit import BySuit
from bridgetypes.calls import PASS, Call
from bridgetypes.cards import Card
from bridgetypes.deck import HAND_SIZE
from bridgetypes.ranks import Rank
from bridgetypes.suits import Suit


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
    def shape(self) -> Shape:
        return BySuit.each(lambda s: len(self.holding(s)))

    @property
    def klass(self) -> HandClass:
        """The hand's class: the valuations the compiler proves the system over."""
        ranks = [c.rank for c in self.cards]
        return HandClass(
            self.shape,
            sum(r.hcp for r in ranks),
            ranks.count(Rank.ACE),
            ranks.count(Rank.KING),
        )

    @property
    def placement(self) -> Placement:
        """Which of its ace, king and queen each suit holds."""
        return BySuit.each(lambda s: frozenset(self.holding(s)) & frozenset(TOP))

    def meets(self, need: Constraint) -> bool:
        """Does this hand meet `need`, where its honours are included?"""
        return need.holds(self.klass, self.placement)


def position(auction: Sequence[Call]) -> str:
    """The exported path that describes the position after `auction`.

    Opening does not depend on how many players passed first, so the export
    starts every auction at its first bid: leading passes are dropped.
    """
    first = next((i for i, c in enumerate(auction) if c.acts), len(auction))
    return "/".join(c.segment for c in auction[first:])


@dataclass(frozen=True, slots=True)
class Option:
    """One call the system makes at a position."""

    call: Call
    priority: int
    #: The hands it is made with: its exported `when`, read back.
    when: Constraint
    why: str
    promises: tuple[str, ...]
    convention: str | None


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
    #: The exported path the call was looked up at.
    path: str
    #: False when the system has no rule for this position and hand, and the
    #: bidder passed for want of one.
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


def open_position(auction: Sequence[Call]) -> str:
    """`position(auction)`, refusing an auction that is already over."""
    if Auction(tuple(auction)).finished:
        raise ValueError(f"the auction {'-'.join(c.segment for c in auction)} is over")
    return position(auction)


def pick(
    system_id: str, options: Sequence[Option] | None, hand: Hand, auction: Sequence[Call]
) -> Choice:
    """The first of `options` (highest priority first) that `hand` holds; a
    pass, not found, when none does. Every bidder decides through this."""
    state = Auction(tuple(auction))
    path = position(auction)
    hc, placement = hand.klass, hand.placement
    for opt in options or ():
        if opt.when.holds(hc, placement):
            if not state.is_legal(opt.call):
                raise ValueError(f"{system_id}: {opt.call} is not legal after {path!r}")
            return Choice(opt.call, path, True, opt.why, opt.promises, opt.convention)
    return Choice(PASS, path, False)
