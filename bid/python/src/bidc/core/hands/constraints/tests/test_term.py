"""`Term`: a conjunction of atoms — its order, its parts, its algebra and its mask."""

from __future__ import annotations

import pytest

from bidc.core.hands.constraints.bound import Bound
from bidc.core.hands.constraints.longer import Longer
from bidc.core.hands.constraints.note import Note
from bidc.core.hands.constraints.range import Range
from bidc.core.hands.constraints.term import Term
from bidc.core.hands.honours import Ak, Top
from bidc.core.hands.masks import universe
from bidc.core.hands.metrics import HCP, Length, SupportPoints
from bidc.core.hands.models import HandClass
from bridgetypes.by_suit import BySuit

HCP_12 = Bound(HCP, Range(12, None))
SPADES_5 = Bound(Length("S"), Range(5, None))
HEARTS_4 = Bound(Length("H"), Range(None, 4))
SPADE_CONTROL = Bound(Ak("S"), Range(1, None))


def test_bounds_are_kept_in_metric_then_suit_order_whatever_order_they_come_in():
    a = Term((SPADES_5, HCP_12, HEARTS_4))
    b = Term((HEARTS_4, SPADES_5, HCP_12))
    assert a.bounds == (HCP_12, HEARTS_4, SPADES_5)
    assert a == b


def test_a_term_refuses_two_bounds_on_one_metric():
    with pytest.raises(ValueError, match="twice"):
        Term((HCP_12, Bound(HCP, Range(None, 14))))


def test_bound_reads_one_metric():
    t = Term((HCP_12, SPADES_5))
    assert t.bound(HCP) == Range(12, None)
    assert t.bound(Length("S")) == Range(5, None)
    assert t.bound(Length("H")) is None


def test_bounds_on_where_honours_are_are_set_apart():
    t = Term((HCP_12, SPADE_CONTROL))
    assert t.placed() == [(Ak("S"), Range(1, None))]
    assert t.has_honours()
    assert t.coarse() == Term((HCP_12,))
    plain = Term((HCP_12,))
    assert not plain.has_honours()
    assert plain.coarse() is plain


def test_holds_ignores_notes_and_where_honours_are():
    hc = HandClass(BySuit(3, 3, 2, 5), 12, 1, 1)  # five spades, two hearts
    assert Term((HCP_12, SPADES_5), notes=(Note("x"),)).holds(hc)
    assert Term((HCP_12, SPADE_CONTROL)).holds(hc)
    assert not Term((Bound(HCP, Range(13, None)),)).holds(hc)
    assert not Term(longer=(Longer("H", "S"),)).holds(hc)


def test_its_mask_is_exactly_the_classes_it_holds_for():
    for t in (
        Term((HCP_12, SPADES_5)),
        Term((HCP_12,), longer=(Longer("S", "H"),)),
        Term((Bound(SupportPoints("H"), Range(6, 9)), HEARTS_4)),
        Term((HCP_12, SPADE_CONTROL)),
        Term(),
    ):
        slow = 0
        for i, hc in enumerate(universe()):
            if t.holds(hc):
                slow |= 1 << i
        assert t.mask() == slow, t


def test_conjoin_intersects_a_metric_bounded_in_both():
    a = Term((Bound(HCP, Range(12, 17)),))
    b = Term((Bound(HCP, Range(15, 20)), SPADES_5))
    assert a.conjoin(b) == Term((Bound(HCP, Range(15, 17)), SPADES_5))


def test_conjoin_is_none_when_a_metrics_ranges_do_not_meet():
    a = Term((Bound(HCP, Range(12, 14)),))
    b = Term((Bound(HCP, Range(15, 17)),))
    assert a.conjoin(b) is None


def test_conjoin_keeps_each_comparison_and_note_once():
    a = Term(longer=(Longer("H", "S"),), notes=(Note("x"),))
    b = Term(longer=(Longer("H", "S"), Longer("D", "C")), notes=(Note("x"), Note("y")))
    both = a.conjoin(b)
    assert both is not None
    assert both.longer == (Longer("H", "S"), Longer("D", "C"))
    assert both.notes == (Note("x"), Note("y"))


def test_a_term_exports_each_metric_once_in_order():
    t = Term(
        (SPADES_5, HCP_12, HEARTS_4, Bound(Top("S"), Range(2, None))),
        longer=(Longer("S", "H"),),
        notes=(Note("x"),),
    )
    out = t.to_json()
    assert list(out) == ["hcp", "length", "top", "longer", "notes"]
    assert out == {
        "hcp": {"min": 12},
        "length": {"H": {"max": 4}, "S": {"min": 5}},
        "top": {"S": {"min": 2}},
        "longer": [{"longer": "S", "shorter": "H"}],
        "notes": ["x"],
    }


def test_a_term_exports_support_points_for_one_trump_suit_only():
    t = Term(
        (Bound(SupportPoints("D"), Range(10, None)), Bound(SupportPoints("S"), Range(14, None)))
    )
    with pytest.raises(ValueError, match="two trump suits"):
        t.to_json()


def test_a_term_reads_as_a_rule_writes_it():
    t = Term((SPADES_5, HCP_12), longer=(Longer("S", "H"),), notes=(Note("x"),))
    assert str(t) == 'hcp 12+, S 5+, S>H, "x"'
    assert str(Term()) == "any"
