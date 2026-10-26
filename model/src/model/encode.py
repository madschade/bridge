"""Hands, auctions and vulnerability as the numbers a model reads.

A hand is 52 zeros and ones, one per card. An auction is the ids of its calls,
padded to `MAX_CALLS`. A call is chosen as an index into `CALLS`.
"""

from __future__ import annotations

from collections.abc import Sequence

import numpy as np

_SUITS = "SHDC"
_RANKS = "AKQJT98765432"

#: Every call, numbered from 1; 0 pads an auction.
CALLS = ("P", "X", "XX", *(f"{level}{d}" for level in range(1, 8) for d in "CDHSN"))
CALL_ID = {c: i + 1 for i, c in enumerate(CALLS)}

#: The longest auction before a call that a model reads; a longer one is cut
#: to its last `MAX_CALLS` calls.
MAX_CALLS = 32


def hand_vector(cards: Sequence[str]) -> np.ndarray:
    """One entry per card of the deck, 1 for the cards held."""
    v = np.zeros(52, dtype=np.uint8)
    for c in cards:
        v[_SUITS.index(c[0]) * 13 + _RANKS.index(c[1])] = 1
    return v


def auction_vector(auction: Sequence[str]) -> tuple[np.ndarray, int]:
    """The call ids of `auction` padded to `MAX_CALLS`, and how many there are."""
    calls = list(auction)[-MAX_CALLS:]
    v = np.zeros(MAX_CALLS, dtype=np.int8)
    v[: len(calls)] = [CALL_ID[c] for c in calls]
    return v, len(calls)


def vul_vector(ours: bool, theirs: bool) -> np.ndarray:
    return np.array([ours, theirs], dtype=np.uint8)


def hands_vector(hands: Sequence[Sequence[str]]) -> np.ndarray:
    """Several hands one after another: 52 entries each."""
    return np.concatenate([hand_vector(h) for h in hands])
