"""`Card`: two letters, suit then rank."""

from __future__ import annotations

import json

import pytest

from bridgetypes.cards import DECK, Card
from bridgetypes.ranks import Rank
from bridgetypes.suits import Suit


def test_a_card_is_its_two_letters():
    c = Card("SA")
    assert c == "SA" and hash(c) == hash("SA") and repr(c) == "'SA'"
    assert json.dumps([c]) == '["SA"]'
    held: dict[str, int] = {c: 1}
    assert held["SA"] == 1


def test_a_card_knows_its_suit_and_rank():
    c = Card.of(Suit.HEARTS, Rank.TEN)
    assert c == "HT"
    assert c.suit is Suit.HEARTS and c.rank is Rank.TEN


@pytest.mark.parametrize("text", ["", "S", "SAK", "XA", "S1", "as"])
def test_anything_else_is_not_a_card(text):
    with pytest.raises(ValueError, match="not a card"):
        Card(text)


def test_the_deck_is_every_card_once_in_order():
    assert len(DECK) == len(set(DECK)) == 52
    assert DECK[0] == "C2" and DECK[12] == "CA" and DECK[-1] == "SA"
    assert sorted(DECK, key=lambda c: c.order) == list(DECK)
