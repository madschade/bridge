"""Deals: PBN, and the boards a seed deals."""

from __future__ import annotations

import pytest

from bridgetypes.cards import DECK
from bridgetypes.deal import (
    BOARD_SEATS,
    board_deal,
    board_seed,
    deal_board,
    deal_pbn,
    hand_pbn,
    parse_deal,
    parse_hand,
)
from bridgetypes.seats import Seat

PBN = "N:AKQJ.AKQ.AKQ.AKQ 432.432.432.5432 T98.T98.T98.T987 765.J765.J765.J6"


def test_pbn_round_trips():
    deal = parse_deal(PBN)
    assert deal[Seat.NORTH][-1] == "SA"
    assert deal_pbn(deal) == PBN
    assert hand_pbn(parse_hand("AKQ.T98.765.432")) == "AKQ.T98.765.432"


def test_a_deal_starts_from_the_seat_named():
    assert parse_deal("E:" + PBN[2:])[Seat.EAST] == parse_deal(PBN)[Seat.NORTH]


@pytest.mark.parametrize(
    "pbn", ["N:AKQ", "X:" + PBN[2:], "N:" + " ".join([PBN[2:].split()[0]] * 4)]
)
def test_a_bad_deal_is_rejected(pbn):
    with pytest.raises(ValueError):
        parse_deal(pbn)


def test_a_board_is_dealt_from_its_seed_and_number_alone():
    deal, _ = board_deal(3, 5)
    assert sorted(c for h in deal.values() for c in h) == sorted(DECK)
    assert board_deal(3, 5) == board_deal(3, 5)
    assert board_deal(3, 5) != board_deal(4, 5)


def test_a_board_is_the_deal_and_dealer_the_website_gives_its_seed():
    dealer, hands = deal_board(42)
    assert dealer == "E"
    assert hands[Seat.WEST] == (
        "C4",
        "C8",
        "D2",
        "D3",
        "DQ",
        "DA",
        "HT",
        "HJ",
        "S4",
        "S6",
        "ST",
        "SQ",
        "SA",
    )
    assert sorted(c for h in hands.values() for c in h) == sorted(DECK)
    assert [deal_board(s)[0] for s in range(4)] == list(BOARD_SEATS)
    assert deal_board(2**32 + 5) == deal_board(5)


def test_a_board_seed_gives_the_dealer_asked_for():
    for dealer in BOARD_SEATS:
        for rand in (0, 1, 7, 2**32 - 1):
            seed = board_seed(dealer, rand)
            assert 0 < seed < 2**32 and deal_board(seed)[0] == dealer
