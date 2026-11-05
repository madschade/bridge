"""Conditions: patterns of words and slots, found by the words a guard writes."""

from __future__ import annotations

import pytest

from bidc.core.conditions import Conditions, Slot, compare
from bidc.core.lang.errors import SourceError


@pytest.mark.parametrize(
    ("value", "count", "holds"),
    [(3, "3", True), (3, ">=1", True), (3, "<= 2", False), (3, "<4", True), (3, ">3", False)],
)
def test_compare_reads_a_count_as_a_guard_writes_it(value, count, holds):
    assert compare(value, count) is holds


def test_a_count_that_is_not_one_is_an_error():
    with pytest.raises(SourceError, match="is not a count"):
        compare(1, "many")


def test_a_condition_is_found_by_its_words_and_slots():
    c = Conditions()

    @c("opened", Slot.CLASS, "as", Slot.VAR)
    def _opened_as(cls: str, var: str) -> bool:
        return True

    @c("opened", Slot.CLASS)
    def _opened(cls: str) -> bool:
        return True

    found = c.find(["opened", "1-major", "as", "M"], None)
    assert found is not None and found[0].test is _opened_as and found[1] == ["1-major", "M"]
    found = c.find(["opened", "suit"], None)
    assert found is not None and found[0].test is _opened
    assert c.find(["opened"], None) is None
    assert c.find(["closed", "suit"], None) is None
    assert c.vocabulary() == ("opened",)


def test_a_call_class_slot_takes_only_a_call_class():
    c = Conditions()
    c("opened", Slot.CLASS)(lambda cls: True)
    with pytest.raises(SourceError, match="unknown call class"):
        c.find(["opened", "1-majr"], None)
