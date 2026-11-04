"""The deck in numbers: cards in a hand, copies of each rank, and HCP."""

from __future__ import annotations

from typing import Final

from .ranks import Rank
from .suits import Suit

#: Cards dealt to each hand: the 52 cards shared among four players.
HAND_SIZE: Final = 13

#: How many cards of each rank the deck holds: one per suit, so four aces.
PER_RANK: Final = len(Suit)

#: HCP in the whole deck.
DECK_HCP: Final = sum(r.hcp for r in Rank) * PER_RANK

#: The most HCP one hand can hold: its thirteen cards the highest there are —
#: the four aces, kings and queens, and a jack.
MAX_HCP: Final = sum(sorted((r.hcp for r in Rank for _ in Suit), reverse=True)[:HAND_SIZE])
