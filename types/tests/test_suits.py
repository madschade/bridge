"""Suits and strains: equal to their letters, ordered, and named."""

from __future__ import annotations

import json

from bridgetypes.suits import Strain, Suit


def test_members_are_their_letters():
    assert Strain.NOTRUMP == "N" and Suit("S") is Suit.SPADES
    assert {"S": 1}[Suit.SPADES] == 1
    assert f"{Strain.HEARTS}" == "H" and json.dumps(Strain.CLUBS) == '"C"'
    assert "N" in Strain and "N" not in Suit


def test_strains_are_ordered_clubs_to_notrump():
    assert [s.order for s in Strain] == [0, 1, 2, 3, 4]
    assert Strain.SPADES.order > Strain.HEARTS.order


def test_names_and_symbols():
    assert [s.symbol for s in Strain] == ["♣", "♦", "♥", "♠", "NT"]
    assert [s.word for s in Suit] == ["clubs", "diamonds", "hearts", "spades"]


def test_suits_and_strains_convert():
    assert all(s.strain.suit is s for s in Suit)
    assert Strain.NOTRUMP.suit is None


def test_majors_and_minors():
    assert [s for s in Suit if s.is_major] == [Suit.HEARTS, Suit.SPADES]
    assert [s for s in Suit if s.is_minor] == [Suit.CLUBS, Suit.DIAMONDS]


def test_game_is_three_notrump_four_of_a_major_five_of_a_minor():
    assert {s: s.game_level for s in Strain} == {"C": 5, "D": 5, "H": 4, "S": 4, "N": 3}
