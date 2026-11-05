"""Choosing a call: a hand, the options at a position, and the one that fits.

Every bidder decides through `pick`, whatever it reads its options from, so two
bidders over the same system cannot disagree. Pure Python: no SQLite, no I/O.

A card is two characters, suit then rank: `SA`, `HT`, `C2`. A call is its path
segment: `1C`, `3N`, `P`, `X`, `XX`.
"""

from __future__ import annotations

from collections.abc import Iterable, Sequence
from dataclasses import dataclass
from typing import Required, TypedDict

from bidc.core.hands.constraints.constraint import Constraint
from bidc.core.hands.honours import TOP, Placement
from bidc.core.hands.models import HandClass, Shape
from bridgetypes.auction import parse_path
from bridgetypes.by_suit import BySuit
from bridgetypes.calls import parse_call
from bridgetypes.deck import HAND_SIZE
from bridgetypes.ranks import Rank
from bridgetypes.suits import Suit


@dataclass(frozen=True, slots=True)
class Hand:
    """Thirteen cards, and every fact a `when` reads from them."""

    cards: tuple[str, ...]

    @classmethod
    def of(cls, cards: Iterable[str]) -> Hand:
        cards = tuple(cards)
        if len(cards) != HAND_SIZE or len(set(cards)) != HAND_SIZE:
            raise ValueError(f"a hand is {HAND_SIZE} distinct cards, given {cards!r}")
        for c in cards:
            if len(c) != 2 or c[0] not in Suit or c[1] not in Rank:
                raise ValueError(f"not a card: {c!r}")
        return cls(cards)

    def holding(self, suit: str) -> str:
        """The ranks held in `suit`."""
        return "".join(c[1] for c in self.cards if c[0] == suit)

    @property
    def shape(self) -> Shape:
        return BySuit.each(lambda s: len(self.holding(s)))

    @property
    def klass(self) -> HandClass:
        """The hand's class: the valuations the compiler proves the system over."""
        ranks = [Rank(c[1]) for c in self.cards]
        return HandClass(
            self.shape,
            sum(r.hcp for r in ranks),
            ranks.count(Rank.ACE),
            ranks.count(Rank.KING),
        )

    @property
    def placement(self) -> Placement:
        """Which of its ace, king and queen each suit holds."""
        return BySuit.each(lambda s: frozenset(Rank(r) for r in self.holding(s)) & frozenset(TOP))

    def meets(self, need: Constraint) -> bool:
        """Does this hand meet `need`, where its honours are included?"""
        return need.holds(self.klass, self.placement)


def position(auction: Sequence[str]) -> str:
    """The exported path that describes the position after `auction`.

    Opening does not depend on how many players passed first, so the export
    starts every auction at its first bid: leading passes are dropped.
    """
    calls = list(auction)
    while calls and calls[0] == "P":
        calls.pop(0)
    return "/".join(calls)


@dataclass(frozen=True, slots=True)
class Option:
    """One call the system makes at a position."""

    call: str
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

    call: str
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
        return ChoiceJson(call=self.call, path=self.path, found=self.found, **said)


def open_position(auction: Sequence[str]) -> str:
    """`position(auction)`, refusing an auction that is already over."""
    if parse_path("/".join(auction)).finished:
        raise ValueError(f"the auction {'-'.join(auction)} is over")
    return position(auction)


def pick(
    system_id: str, options: Sequence[Option] | None, hand: Hand, auction: Sequence[str]
) -> Choice:
    """The first of `options` (highest priority first) that `hand` holds; a
    pass, not found, when none does. Every bidder decides through this."""
    state = parse_path("/".join(auction))
    path = position(auction)
    hc, placement = hand.klass, hand.placement
    for opt in options or ():
        if opt.when.holds(hc, placement):
            if not state.is_legal(parse_call(opt.call)):
                raise ValueError(f"{system_id}: {opt.call} is not legal after {path!r}")
            return Choice(opt.call, path, True, opt.why, opt.promises, opt.convention)
    return Choice("P", path, False)
