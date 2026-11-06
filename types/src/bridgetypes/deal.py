"""Deals: hands written as PBN, and the deals a seed or a board number names.

`parse_deal("N:AKQJ.AKQ.AKQ.AKQ 432.432.432.5432 T98.T98.T98.T987 765.J765.J765.J6")`
is a `Deal`, North's hand first; `deal_pbn` writes it back. `board_deal(seed, board)`
is board `board` of a run seeded `seed`, and `deal_board(seed)` the board a
seed names on the website.

A card is a `Card`, two letters (`SA`), and a hand a tuple of them in card
order, so a deal is JSON as-is, and a runtime in another language needs no
conversion layer.
"""

from __future__ import annotations

from collections.abc import Iterable, Iterator, Mapping, Sequence

from .cards import DECK, Card
from .deck import HAND_SIZE
from .rng import Rng
from .seats import Seat
from .suits import Suit

#: The four hands, by seat, each in card order.
Deal = dict[Seat, tuple[Card, ...]]


def ordered(cards: Iterable[Card]) -> list[Card]:
    """Cards in card order: clubs to spades, two to ace."""
    return sorted(cards, key=lambda c: c.order)


def hand_pbn(cards: Iterable[Card]) -> str:
    """One hand in PBN order, spades first: `AKQ.T98.765.432`."""
    by_suit = {s: "" for s in Suit}
    for c in sorted(cards, key=lambda c: c.order, reverse=True):
        by_suit[c.suit] += c[1]
    return ".".join(by_suit[s] for s in reversed(Suit))


def parse_hand(pbn: str) -> tuple[Card, ...]:
    holdings = pbn.split(".")
    if len(holdings) != len(Suit):
        raise ValueError(f"a hand has four suits separated by '.': {pbn!r}")
    cards: list[Card] = []
    bad: list[str] = []
    for s, h in zip(reversed(Suit), holdings, strict=True):
        for r in h.upper():
            try:
                cards.append(Card(s + r))
            except ValueError:
                bad.append(s + r)
    if bad:
        raise ValueError(f"not cards: {bad} in {pbn!r}")
    return tuple(ordered(cards))


def deal_pbn(hands: Mapping[Seat, Iterable[Card]]) -> str:
    return "N:" + " ".join(hand_pbn(hands[s]) for s in Seat)


def parse_deal(pbn: str) -> Deal:
    """`N:<hand> <hand> <hand> <hand>`, clockwise from the named seat."""
    first, _, body = pbn.partition(":")
    hands = body.split()
    if first not in Seat or len(hands) != len(Seat):
        raise ValueError(f"a deal is 'N:' followed by four hands: {pbn!r}")
    out = {Seat(first).after(i): parse_hand(h) for i, h in enumerate(hands)}
    seen = [c for h in out.values() for c in h]
    if len(seen) != len(set(seen)):
        raise ValueError(f"a card appears twice in {pbn!r}")
    return out


#: The order a board's hands are dealt in, and its dealer is picked from.
BOARD_SEATS = (Seat.WEST, Seat.NORTH, Seat.EAST, Seat.SOUTH)
_U32 = 0xFFFFFFFF


def _mulberry32(seed: int) -> Iterator[float]:
    """Floats in `[0, 1)`: mulberry32, as JavaScript computes it."""
    a = seed & _U32
    while True:
        a = (a + 0x6D2B79F5) & _U32
        t = ((a ^ (a >> 15)) * (a | 1)) & _U32
        t = (t ^ ((t + (((t ^ (t >> 7)) * (t | 61)) & _U32)) & _U32)) & _U32
        yield ((t ^ (t >> 14)) & _U32) / 4294967296


def deal_board(seed: int) -> tuple[Seat, Deal]:
    """The dealer and hands a seed names on the website (a practice link, a
    table's board). mulberry32 from the seed shuffles the deck in `DECK` order,
    Fisher-Yates from the last card; West takes the first 13, then North,
    East and South. The dealer is `BOARD_SEATS[seed % 4]`."""
    deck = list(DECK)
    rng = _mulberry32(seed)
    for i in range(len(deck) - 1, 0, -1):
        j = int(next(rng) * (i + 1))
        deck[i], deck[j] = deck[j], deck[i]
    hands = {s: _hand(deck, i) for i, s in enumerate(BOARD_SEATS)}
    return BOARD_SEATS[(seed & _U32) % len(BOARD_SEATS)], hands


def board_seed(dealer: Seat, rand: int) -> int:
    """A seed, from any 32-bit `rand`, whose board `dealer` deals. Never 0: the
    website treats 0 as no seed."""
    n = len(BOARD_SEATS)
    return (rand & _U32) - (rand & _U32) % n + BOARD_SEATS.index(dealer) or n


def random_deal(rng: Rng) -> Deal:
    """Shuffle the deck in `DECK` order and give 13 cards to each seat, N first."""
    deck = list(DECK)
    rng.shuffle(deck)
    return {s: _hand(deck, i) for i, s in enumerate(Seat)}


def _hand(deck: Sequence[Card], i: int) -> tuple[Card, ...]:
    """The `i`th hand dealt from `deck`, in card order."""
    return tuple(ordered(deck[HAND_SIZE * i : HAND_SIZE * (i + 1)]))


def board_deal(seed: int, board: int) -> tuple[Deal, int]:
    """Board `board` of the run seeded `seed`: its deal and its play seed.

    Each board is made from `seed` and its own number alone, so any board can
    be dealt without dealing the ones before it, and board 734512 is the same
    whichever worker plays it.
    """
    rng = Rng(Rng((seed << 32) ^ board).next_u64())
    return random_deal(rng.fork()), rng.next_u64()
