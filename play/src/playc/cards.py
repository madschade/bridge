"""Cards, seats and deals, as plain strings.

A card is two characters, suit then rank: `SA`, `HT`, `C2`. A seat is one of
`N E S W`. Both are strings so that every view, log and compiled strategy is
JSON as-is, and a runtime in another language needs no conversion layer.
"""

from __future__ import annotations

from collections.abc import Iterable

from .rng import Rng

#: Ascending: clubs lowest. Card order everywhere (sorting, tie-breaking, the
#: order a selector walks) is suit by this, then rank.
SUITS = "CDHS"
RANKS = "23456789TJQKA"
SEATS = "NESW"
#: A contract's denomination: a suit, or `N` for notrump.
DENOMS = "CDHSN"
#: The cards that count as honours when deciding whether one was led.
HONOURS = "TJQKA"

DECK: tuple[str, ...] = tuple(s + r for s in SUITS for r in RANKS)


def suit(card: str) -> str:
    return card[0]


def rank(card: str) -> int:
    """0 for a two, 12 for an ace."""
    return RANKS.index(card[1])


def card_key(card: str) -> tuple[int, int]:
    return SUITS.index(card[0]), RANKS.index(card[1])


def ordered(cards: Iterable[str]) -> list[str]:
    """Cards in canonical order: clubs to spades, two to ace."""
    return sorted(cards, key=card_key)


def is_card(text: str) -> bool:
    return len(text) == 2 and text[0] in SUITS and text[1] in RANKS


def next_seat(seat: str, step: int = 1) -> str:
    return SEATS[(SEATS.index(seat) + step) % 4]


def partner(seat: str) -> str:
    return next_seat(seat, 2)


def side(seat: str) -> str:
    return "NS" if seat in "NS" else "EW"


def hand_pbn(cards: Iterable[str]) -> str:
    """One hand in PBN order, spades first: `AKQ.T98.765.432`."""
    by_suit = {s: "" for s in SUITS}
    for c in sorted(cards, key=card_key, reverse=True):
        by_suit[c[0]] += c[1]
    return ".".join(by_suit[s] for s in reversed(SUITS))


def parse_hand(pbn: str) -> tuple[str, ...]:
    holdings = pbn.split(".")
    if len(holdings) != 4:
        raise ValueError(f"a hand has four suits separated by '.': {pbn!r}")
    cards = [s + r for s, h in zip(reversed(SUITS), holdings, strict=True) for r in h.upper()]
    bad = [c for c in cards if not is_card(c)]
    if bad:
        raise ValueError(f"not cards: {bad} in {pbn!r}")
    return tuple(ordered(cards))


def deal_pbn(hands: dict[str, Iterable[str]]) -> str:
    return "N:" + " ".join(hand_pbn(hands[s]) for s in SEATS)


def parse_deal(pbn: str) -> dict[str, tuple[str, ...]]:
    """`N:<hand> <hand> <hand> <hand>`, clockwise from the named seat."""
    first, _, body = pbn.partition(":")
    hands = body.split()
    if first not in SEATS or len(hands) != 4:
        raise ValueError(f"a deal is 'N:' followed by four hands: {pbn!r}")
    out = {next_seat(first, i): parse_hand(h) for i, h in enumerate(hands)}
    seen = [c for h in out.values() for c in h]
    if len(seen) != len(set(seen)):
        raise ValueError(f"a card appears twice in {pbn!r}")
    return out


def random_deal(rng: Rng) -> dict[str, tuple[str, ...]]:
    """Shuffle the deck in `DECK` order and give 13 cards to each seat, N first."""
    deck = list(DECK)
    rng.shuffle(deck)
    return {s: tuple(ordered(deck[13 * i : 13 * i + 13])) for i, s in enumerate(SEATS)}
