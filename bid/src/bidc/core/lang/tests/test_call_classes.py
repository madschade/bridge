"""Call classes: the kinds of bid a guard names."""

from __future__ import annotations

import pytest

from bidc.core.lang.call_classes import CALL_CLASSES, is_class
from bridgetypes.calls import DOUBLE, PASS, parse_call


@pytest.mark.parametrize(
    ("name", "yes", "no"),
    [
        ("1-major", ["1H", "1S"], ["1D", "2H", "1N"]),
        ("1-minor", ["1C", "1D"], ["1H", "2C"]),
        ("1-suit", ["1C", "1S"], ["1N", "2S"]),
        ("1NT", ["1N"], ["2N", "1S"]),
        ("2N", ["2N"], ["1N"]),
        ("3NT", ["3N"], ["4N"]),
        ("4N", ["4N"], ["3N"]),
        ("2C", ["2C"], ["2D", "3C"]),
        ("weak-two", ["2D", "2H", "2S"], ["2C", "2N", "3S"]),
        ("preempt", ["3C", "4S", "5D"], ["2S", "3N"]),
        ("major", ["1H", "4S"], ["1N", "3D"]),
        ("minor", ["2C", "5D"], ["2H"]),
        ("suit", ["1C", "7S"], ["3N"]),
        ("notrump", ["1N", "6N"], ["6S"]),
    ],
)
def test_a_class_holds_for_its_bids_only(name, yes, no):
    assert all(is_class(parse_call(c), name) for c in yes), name
    assert not any(is_class(parse_call(c), name) for c in no), name


def test_only_any_names_a_pass_or_a_double():
    assert is_class(PASS, "any") and is_class(DOUBLE, "any")
    assert not any(is_class(PASS, n) for n in CALL_CLASSES - {"any"})
