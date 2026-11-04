"""Hands, auctions and vulnerability as the numbers a model reads.

A hand is 52 zeros and ones, one per card. An auction is the ids of its calls,
padded to `MAX_CALLS`. A call is chosen as an index into `CALLS`.
"""

from __future__ import annotations

from collections.abc import Sequence

import numpy as np

from bridgetypes.calls import DOUBLE, PASS, REDOUBLE, all_bids
from bridgetypes.cards import DECK, Card
from bridgetypes.ranks import Rank
from bridgetypes.suits import Suit

# A hand's vector runs spades first and, within a suit, ace first: the order the
# trained weights read it in.
_SUITS = tuple(reversed(Suit))
_RANKS = tuple(reversed(Rank))

#: Every call, numbered from 1; 0 pads an auction.
CALLS = tuple(c.segment for c in (PASS, DOUBLE, REDOUBLE, *all_bids()))
CALL_ID = {c: i + 1 for i, c in enumerate(CALLS)}

#: The longest auction before a call that a model reads; a longer one is cut
#: to its last `MAX_CALLS` calls.
MAX_CALLS = 32


def hand_vector(cards: Sequence[Card]) -> np.ndarray:
    """One entry per card of the deck, 1 for the cards held."""
    v = np.zeros(len(DECK), dtype=np.uint8)
    for c in cards:
        v[_SUITS.index(c.suit) * len(Rank) + _RANKS.index(c.rank)] = 1
    return v


def auction_vector(auction: Sequence[str]) -> tuple[np.ndarray, int]:
    """The call ids of `auction` padded to `MAX_CALLS`, and how many there are."""
    calls = list(auction)[-MAX_CALLS:]
    v = np.zeros(MAX_CALLS, dtype=np.int8)
    v[: len(calls)] = [CALL_ID[c] for c in calls]
    return v, len(calls)


def vul_vector(ours: bool, theirs: bool) -> np.ndarray:
    return np.array([ours, theirs], dtype=np.uint8)


def hands_vector(hands: Sequence[Sequence[Card]]) -> np.ndarray:
    """Several hands one after another: 52 entries each."""
    return np.concatenate([hand_vector(h) for h in hands])
