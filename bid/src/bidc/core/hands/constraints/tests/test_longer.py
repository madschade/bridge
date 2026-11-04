"""`Longer`: one suit compared with another."""

from __future__ import annotations

from bidc.core.hands.constraints.longer import Longer
from bidc.core.hands.masks import universe
from bidc.core.hands.models import HandClass
from bridgetypes.by_suit import BySuit

FIVE_FOUR = HandClass(BySuit(2, 2, 4, 5), 12)
FOUR_FOUR = HandClass(BySuit(3, 2, 4, 4), 12)


def test_longer_is_strict_unless_or_equal():
    assert Longer("S", "H").holds(FIVE_FOUR)
    assert not Longer("S", "H").holds(FOUR_FOUR)
    assert Longer("S", "H", or_equal=True).holds(FOUR_FOUR)
    assert not Longer("H", "S", or_equal=True).holds(FIVE_FOUR)


def test_its_mask_is_exactly_the_classes_it_holds_for():
    for lg in (Longer("S", "H"), Longer("C", "D", or_equal=True)):
        slow = 0
        for i, hc in enumerate(universe()):
            if lg.holds(hc):
                slow |= 1 << i
        assert lg.mask() == slow, lg


def test_it_reads_and_exports_as_a_rule_writes_it():
    assert str(Longer("H", "S")) == "H>S"
    assert str(Longer("H", "S", or_equal=True)) == "H>=S"
    assert Longer("H", "S").to_json() == {"longer": "H", "shorter": "S"}
    assert Longer("H", "S", or_equal=True).to_json() == {
        "longer": "H",
        "shorter": "S",
        "orEqual": True,
    }


def test_a_terms_comparisons_export_together():
    held = [Longer("H", "S"), Longer("D", "C", or_equal=True)]
    assert Longer.when(held) == {
        "longer": [
            {"longer": "H", "shorter": "S"},
            {"longer": "D", "shorter": "C", "orEqual": True},
        ]
    }
