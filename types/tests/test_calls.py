"""Calls: each type spells, shows and serialises itself, and says what it does."""

from __future__ import annotations

from typing import Any

import pytest

from bridgetypes.calls import (
    DOUBLE,
    PASS,
    REDOUBLE,
    Bid,
    Double,
    Pass,
    Redouble,
    all_bids,
    call_from_json,
    parse_call,
)
from bridgetypes.suits import Strain


def test_a_bid_has_a_level_and_strain():
    bid = Bid(3, Strain.NOTRUMP)
    assert bid.strain is Strain.NOTRUMP
    assert (bid.segment, bid.display, bid.rank) == ("3N", "3NT", 14)
    assert bid.to_json() == {"kind": "bid", "level": 3, "strain": "N"}


def test_a_bid_made_from_a_letter_holds_its_strain():
    # As when reading an export, whose strains are letters.
    letter: Any = "N"
    assert Bid(3, letter).strain is Strain.NOTRUMP


@pytest.mark.parametrize(("level", "strain"), [(0, "C"), (8, "S"), (1, "Z")])
def test_an_illegal_bid_is_refused(level: int, strain: Any):
    with pytest.raises(ValueError, match="illegal bid"):
        Bid(level, strain)


def test_pass_double_and_redouble():
    assert [c.segment for c in (PASS, DOUBLE, REDOUBLE)] == ["P", "X", "XX"]
    assert Pass() == PASS and Double() != Redouble()
    assert [c.to_json()["kind"] for c in (PASS, DOUBLE, REDOUBLE)] == ["pass", "double", "redouble"]


def test_each_call_says_what_it_does():
    calls = (Bid(1, Strain.CLUBS), PASS, DOUBLE, REDOUBLE)
    assert [c.acts for c in calls] == [True, False, True, True]
    assert [c.enters for c in calls] == [True, False, True, False]


def test_parse_call_reads_every_segment():
    for c in (*all_bids(), PASS, DOUBLE, REDOUBLE):
        assert parse_call(c.segment) == c
    assert parse_call("1NT") == Bid(1, Strain.NOTRUMP)
    with pytest.raises(ValueError):
        parse_call("1Z")
    assert len(all_bids()) == 35 and all_bids()[0] == Bid(1, Strain.CLUBS)


def test_a_call_reads_back_from_its_json():
    for c in ("1C", "3N", "7S", "P", "X", "XX"):
        call = parse_call(c)
        assert call_from_json(call.to_json()) == call
