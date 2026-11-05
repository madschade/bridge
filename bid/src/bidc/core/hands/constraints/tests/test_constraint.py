"""`Constraint`: a disjunction of terms — its algebra, its exact masks, and its
`when`."""

# The tests read keys of exported `when`s directly: a missing one is a KeyError,
# which fails the test.
# pyright: reportTypedDictNotRequiredAccess=false

from __future__ import annotations

from bidc.core.hands.constraints.bound import Bound
from bidc.core.hands.constraints.constraint import Constraint, bounding
from bidc.core.hands.constraints.range import Range
from bidc.core.hands.constraints.term import Term
from bidc.core.hands.honours import Ak, Local
from bidc.core.hands.masks import class_index, full_mask, universe
from bidc.core.hands.metrics import HCP, Length, SupportPoints
from bidc.core.hands.models import HandClass
from bidc.core.lang.expr import Env, parse_constraint
from bridgetypes.by_suit import BySuit

# --- construction ------------------------------------------------------------


def test_any_holds_every_hand_and_never_none():
    assert Constraint.any().is_any()
    assert Constraint.any().mask() == full_mask()
    assert not Constraint.never().satisfiable()
    assert not Constraint.never().is_any()


def test_of_is_one_term():
    t = Term((Bound(HCP, Range(12, None)),))
    assert Constraint.of(t).terms == (t,)


def test_bounding_holds_every_bound_given():
    c = bounding(Bound(HCP, Range(12, None)), Bound(Length("S"), Range(5, None)))
    assert c == Constraint.of(
        Term((Bound(HCP, Range(12, None)), Bound(Length("S"), Range(5, None))))
    )


def test_a_catchall_carries_its_mask_but_exports_as_any():
    """Its hands are what no sibling claims; the export says nothing, since a
    consumer reaches the lowest-priority rule only when nothing else matched."""
    some = bounding(Bound(HCP, Range(None, 5))).mask()
    c = Constraint.catchall(some)
    assert c.mask() == some
    assert c.is_any()
    assert c.to_json() == {}


# --- algebra -----------------------------------------------------------------


def test_contradiction_is_detected_symbolically():
    c = parse_constraint("hcp 15-17", Env(defs={})).conjoin(
        parse_constraint("hcp 20-21", Env(defs={}))
    )
    assert not c.satisfiable()


def test_conjoin_with_any_is_the_other_side():
    c = bounding(Bound(HCP, Range(12, None)))
    assert Constraint.any().conjoin(c) is c
    assert c.conjoin(Constraint.any()) is c


def test_disjoin_keeps_each_term_once():
    a = bounding(Bound(HCP, Range(12, 14)))
    b = bounding(Bound(HCP, Range(18, 19)))
    assert a.disjoin(b).terms == a.terms + b.terms
    assert a.disjoin(a).terms == a.terms
    assert a.disjoin(b).mask() == a.mask() | b.mask()


def test_support_points_in_two_suits_conjoin_without_losing_hands():
    """A hand showing support points for one suit and then another is described
    by both — conjunction must keep exactly the hands that satisfy both, not
    treat the pair as a contradiction."""

    d = bounding(Bound(SupportPoints("D"), Range(10, None)))
    s = bounding(Bound(SupportPoints("S"), Range(14, None)))
    both = d.conjoin(s)
    assert both.satisfiable()
    assert both.mask() == d.mask() & s.mask()


# --- masks -------------------------------------------------------------------


def test_cached_masks_agree_with_evaluating_every_hand():
    """`Constraint.mask` intersects cached per-atom masks rather than testing each
    hand class; it must yield exactly the set `Term.holds` defines."""

    for src in (
        "hcp 15-17, short 2+, H<=4, S<=4",
        "sp(H) 6-9, H 3+",
        "tp 13+ | r20 20+, hcp 11-12",
        "H>S, S>=D, C<=2",
        'hcp 12+, note "two keycards"',
        "any",
    ):
        c = parse_constraint(src, Env(defs={}))
        slow = 0
        for i, hc in enumerate(universe()):
            if any(t.holds(hc) for t in c.terms):
                slow |= 1 << i
        assert c.mask() == slow, src


def test_notes_are_transparent_to_proofs():
    """The matcher ignores `notes`, so the compiler must too — otherwise a rule
    would prove something the runtime cannot check."""
    plain = parse_constraint("hcp 12+", Env(defs={}))
    noted = parse_constraint('hcp 12+, note "two keycards"', Env(defs={}))
    assert plain.mask() == noted.mask()
    assert noted.to_json()["notes"] == ["two keycards"]


def test_doubletons_counts_suits_exactly_two_long():
    """`doubletons <=1` is what separates balanced from 5-4-2-2."""

    c = parse_constraint("short 2+, doubletons <=1, C<=5, D<=5, H<=5, S<=5", Env(defs={}))

    def holds(hc):
        return bool(c.mask() >> class_index(hc) & 1)

    assert holds(HandClass(BySuit(2, 3, 3, 5), 15, 1, 1))  # 5-3-3-2
    assert holds(HandClass(BySuit(3, 3, 4, 3), 15, 1, 1))  # 3-4-3-3
    assert not holds(HandClass(BySuit(2, 2, 4, 5), 15, 1, 1))  # 5-4-2-2
    assert c.to_json()["doubletons"] == {"max": 1}


def test_where_honours_are_is_exact_only_over_a_local_universe():
    """Coarsely, `ak S 1+` is every hand that could hold a spade honour; over a
    position's refined universe it splits that hand from the ones without."""
    base = bounding(Bound(HCP, Range(4, 4)), Bound(Length("S"), Range(4, 4)))
    local = Local(base.mask())
    with_one = base.conjoin(bounding(Bound(Ak("S"), Range(1, None))))
    without = base.conjoin(bounding(Bound(Ak("S"), Range(0, 0))))
    assert with_one.has_honours() and not base.has_honours()
    assert with_one.mask() == base.mask() == without.mask()
    fine_with, fine_without = with_one.local_mask(local), without.local_mask(local)
    assert fine_with and fine_without
    assert fine_with & fine_without == 0
    assert fine_with | fine_without == local.lift(base.mask())


def test_a_catchall_made_at_a_refined_position_answers_there():
    fine = 0b1011
    c = Constraint.catchall(full_mask(), fine)
    assert c.local_mask(Local(bounding(Bound(HCP, Range(4, 4))).mask())) == fine


# --- export ------------------------------------------------------------------


def test_export_matches_the_matcher_schema():
    c = parse_constraint("hcp 15-17, H<=4, S<=4, short 2+", Env(defs={}))
    assert c.to_json() == {
        "hcp": {"min": 15, "max": 17},
        "length": {"H": {"max": 4}, "S": {"max": 4}},
        "shortness": {"min": 2},
    }


def test_only_metrics_the_matcher_evaluates_are_expressible():
    """The soundness invariant: nothing can narrow the compile-time mask that a
    consumer cannot also evaluate.

    If this ever fails, the compiler is proving coverage over a rule that ships
    as something wider — the exact failure the proofs exist to prevent."""
    exportable = {
        "hcp",
        "totalPoints",
        "supportPoints",
        "ruleOf20",
        "length",
        "shortness",
        "longer",
        "anyOf",
        "notes",
    }
    for src in (
        "hcp 15-17",
        "tp 13+",
        "sp(H) 6-9",
        "r20 20+",
        "H 5+",
        "short 2+",
        "H>S",
        "hcp 13-14 | hcp 18-19",
        'note "two keycards"',
    ):
        out = parse_constraint(src, Env(defs={})).to_json()
        assert set(out) <= exportable, f"{src} exports un-evaluatable keys"


def test_a_narrowing_rule_cannot_export_as_an_empty_one():
    """A rule that narrows the mask must say so in `when`.

    `notes` is the one atom allowed to say nothing, and it is allowed precisely
    because it narrows nothing either."""
    noted = parse_constraint('note "two of the top three honours"', Env(defs={}))
    assert noted.mask() == Constraint.any().mask()
    assert "notes" in noted.to_json()


def test_an_unsatisfiable_constraint_exports_as_a_when_no_hand_meets():
    """Never `{}`, which would match every hand."""
    assert Constraint.never().to_json() == {"hcp": {"min": 99}, "notes": ["unsatisfiable"]}


def test_a_constraint_reads_as_its_cases():
    c = bounding(Bound(HCP, Range(12, 14))).disjoin(bounding(Bound(HCP, Range(18, 19))))
    assert str(c) == "hcp 12-14 | hcp 18-19"
    assert str(Constraint.never()) == "never"
    assert str(Constraint.any()) == "any"


def test_dropping_masks_keeps_a_catchall_s_and_recomputes_the_rest():
    c = parse_constraint("hcp 15-17", Env(defs={}))
    before = c.mask()
    c.drop_masks()
    assert c.mask() == before
    catchall = Constraint.catchall(0b101)
    catchall.drop_masks()
    assert catchall.mask() == 0b101
