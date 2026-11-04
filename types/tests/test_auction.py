"""`Auction`: which calls are legal, who declares, and when the auction ends."""

from __future__ import annotations

from bridgetypes.auction import Auction, parse_path
from bridgetypes.calls import DOUBLE, PASS, REDOUBLE, parse_call
from bridgetypes.seats import Seat

# --- the laws of bridge ---------------------------------------------------


def test_a_bid_must_outrank_the_standing_bid():
    a = parse_path("1H")
    assert not a.is_legal(parse_call("1C"))
    assert a.is_legal(parse_call("1S"))


def test_double_only_acts_on_an_opponent_bid():
    assert parse_path("1H").is_legal(DOUBLE)  # LHO may double
    assert not parse_path("1H/P").is_legal(DOUBLE)  # partner may not


def test_redouble_only_acts_on_an_opponent_double():
    assert parse_path("1H/X").is_legal(REDOUBLE)
    assert not parse_path("1H").is_legal(REDOUBLE)


def test_declarer_first_named_the_strain_for_the_side():
    assert parse_path("").declarer is None
    assert parse_path("1H/P/4H/P/P/P").declarer is Seat.NORTH
    assert parse_path("P/1S/P/2H/P/2S/P/4S").declarer is Seat.EAST
    assert parse_path("1C/1H/P/2H/P/P/P").declarer is Seat.EAST
    assert parse_path("1N/P/2C/P/2D/P/3N").declarer is Seat.NORTH


def test_auction_ends_on_three_passes_after_a_bid():
    assert not parse_path("1H/P/P").finished
    assert parse_path("1H/P/P/P").finished
    assert parse_path("P/P/P/P").finished
    assert not parse_path("P/P/P").finished


def test_pass_is_always_legal_until_the_auction_ends():
    assert Auction().is_legal(PASS)
    assert parse_path("7N/X/XX").is_legal(PASS)
