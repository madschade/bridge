"""`Contract`: parsing, writing, and the contract an auction reaches."""

from __future__ import annotations

import pytest

from bridgetypes.auction import parse_path
from bridgetypes.contract import Contract
from bridgetypes.doubled import Doubled
from bridgetypes.seats import Seat
from bridgetypes.suits import Strain


def test_parse_and_write():
    c = Contract.parse("4sx", "n")
    assert c == Contract(4, Strain.SPADES, Seat.NORTH, Doubled.DOUBLED)
    assert str(c) == "4SX by N"
    assert Contract.parse("3NT", "S").denom is Strain.NOTRUMP
    assert Contract.from_json(c.to_json()) == c


@pytest.mark.parametrize("text", ["8S", "4", "4Q", "4SXXX"])
def test_parse_rejects(text):
    with pytest.raises(ValueError):
        Contract.parse(text, "N")


def test_the_auction_names_the_contract():
    # East named diamonds before West raised them; South doubled and West redoubled.
    a = parse_path("P/1D/P/2D/P/5D/X/XX/P/P/P", Seat.NORTH)
    assert a.contract == Contract(5, Strain.DIAMONDS, Seat.EAST, Doubled.REDOUBLED)
    assert parse_path("1H/X/P/P/P").contract == Contract(
        1, Strain.HEARTS, Seat.NORTH, Doubled.DOUBLED
    )
    assert parse_path("P/P/P/P").contract is None
    assert parse_path("").contract is None
