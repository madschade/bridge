"""Reading a rule's call: fixed calls, and `^`, the cheapest bid in a strain."""

from __future__ import annotations

import pytest

from bidc.core.lang.call_pattern import Cheapest, Fixed, parse_call_pattern
from bidc.core.lang.errors import SourceError
from bridgetypes.auction import Auction, parse_path
from bridgetypes.calls import DOUBLE, PASS, REDOUBLE, Bid
from bridgetypes.suits import Strain


@pytest.mark.parametrize(
    ("text", "call"),
    [
        ("pass", PASS),
        ("P", PASS),
        ("x", DOUBLE),
        ("double", DOUBLE),
        ("XX", REDOUBLE),
        ("redouble", REDOUBLE),
        ("2h", Bid(2, Strain.HEARTS)),
        ("3NT", Bid(3, Strain.NOTRUMP)),
    ],
)
def test_a_fixed_call_is_read_whatever_its_case(text, call):
    assert parse_call_pattern(text) == Fixed(call)


def test_a_caret_reads_a_strain_and_a_count():
    assert parse_call_pattern("^^nt") == Cheapest(Strain.NOTRUMP, 2)


def test_the_cheapest_bid_in_a_strain_depends_on_rank_not_level():
    """`^S` is the cheapest spade bid that outranks the standing bid: over 2H
    it is 2S, as spades outrank hearts at the same level."""

    def resolve(path: str, pattern: str) -> str | None:
        auction = parse_path(path) if path else Auction()
        call = parse_call_pattern(pattern).at(auction)
        return call.segment if call else None

    assert resolve("", "^H") == "1H"
    assert resolve("1H", "^S") == "1S"
    assert resolve("1H", "^C") == "2C"
    assert resolve("1H/1S", "^S") == "2S"
    assert resolve("1H/1S/2H", "^S") == "2S"
    assert resolve("1S/P/2S/3C", "^C") == "4C"
    # Each extra caret is a level higher.
    assert resolve("1H", "^^S") == "2S"
    assert resolve("1H/1S", "^^S") == "3S"
    # Past 7NT there is no bid, and no error.
    assert resolve("7N", "^S") is None


@pytest.mark.parametrize(
    ("text", "message"),
    [
        ("^Z", "not a strain"),
        ("2{M}", "unbound parameter"),
        ("8H", "not a call pattern"),
    ],
)
def test_a_bad_pattern_is_an_error(text, message):
    with pytest.raises(SourceError, match=message):
        parse_call_pattern(text)
