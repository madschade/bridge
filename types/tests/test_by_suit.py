"""`BySuit`: a value per suit."""

from __future__ import annotations

from bridgetypes.by_suit import BySuit
from bridgetypes.suits import Suit


def test_a_value_per_suit_clubs_first():
    shape = BySuit(2, 3, 3, 5)
    assert shape.spades == 5 and shape.of(Suit.CLUBS) == 2 and shape.of("H") == 3
    assert list(shape.items()) == [
        (Suit.CLUBS, 2),
        (Suit.DIAMONDS, 3),
        (Suit.HEARTS, 3),
        (Suit.SPADES, 5),
    ]


def test_it_is_a_tuple_of_four():
    assert BySuit(2, 3, 3, 5) == (2, 3, 3, 5)
    assert hash(BySuit(2, 3, 3, 5)) == hash((2, 3, 3, 5))
    assert sorted([BySuit(1, 0, 0, 0), BySuit(0, 1, 0, 0)])[0] == (0, 1, 0, 0)


def test_each_works_a_value_out_for_every_suit():
    assert BySuit.each(lambda s: s.word) == ("clubs", "diamonds", "hearts", "spades")
