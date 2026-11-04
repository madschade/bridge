"""The deck in numbers."""

from __future__ import annotations

from bridgetypes.deck import DECK_HCP, HAND_SIZE, MAX_HCP, PER_RANK


def test_the_deck():
    assert HAND_SIZE == 13
    assert PER_RANK == 4
    assert DECK_HCP == 40


def test_the_most_a_hand_holds_is_every_ace_king_and_queen_and_a_jack():
    assert MAX_HCP == 4 * (4 + 3 + 2) + 1 == 37
