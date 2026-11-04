"""Factoring a constraint for export: shared factors hoisted, independent
choices as separate `anyOf`s, and exactly the same hands admitted."""

# The tests read keys of exported `when`s directly: a missing one is a KeyError,
# which fails the test.
# pyright: reportTypedDictNotRequiredAccess=false

from __future__ import annotations

import pytest

from bidc.core.hands.masks import universe
from bidc.core.hands.models import HandClass
from bidc.core.lang.expr import Env, parse_constraint
from bridgetypes.when import Limits, When


def test_disjunction_hoists_common_factors():
    """Top-level `when` keys are ANDed with `anyOf`, so a factor shared
    by every branch belongs outside it — that is what keeps a generated `when`
    readable."""
    c = parse_constraint("C 3+, (hcp 13-14 | hcp 18-19)", Env(defs={}))
    out = c.to_json()
    assert out["length"] == {"C": {"min": 3}}
    assert out["anyOf"] == [
        {"hcp": {"min": 13, "max": 14}},
        {"hcp": {"min": 18, "max": 19}},
    ]


def _when_holds(when: When, hc: HandClass) -> bool:
    """Evaluate an exported `when` the way a consumer does: top-level keys ANDed
    with each other, with the `anyOf` and with every `allOf` group."""

    def within(r: Limits, v: int) -> bool:
        return ("min" not in r or v >= r["min"]) and ("max" not in r or v <= r["max"])

    metrics = {
        "hcp": hc.hcp,
        "totalPoints": hc.total_points(),
        "ruleOf20": hc.rule_of_20(),
        "shortness": hc.shortest,
        "doubletons": hc.doubletons,
        "aces": hc.aces,
        "kings": hc.kings,
    }
    for key, v in metrics.items():
        if key in when and not within(when[key], v):
            return False
    if "supportPoints" in when and not within(
        when["supportPoints"], hc.support_points(when["supportPoints"]["trump"])
    ):
        return False
    for suit, r in when.get("length", {}).items():
        if not within(r, hc.length(suit)):
            return False
    for lg in when.get("longer", []):
        a, b = hc.length(lg["longer"]), hc.length(lg["shorter"])
        if not (a >= b if lg.get("orEqual") else a > b):
            return False
    if "anyOf" in when and not any(_when_holds(sub, hc) for sub in when["anyOf"]):
        return False
    return all(_when_holds(group, hc) for group in when.get("allOf", []))


@pytest.mark.parametrize(
    "src",
    [
        "(hcp 13-21 | hcp 11-12, r20 20+), H<=4, S<=4, (D 4+, D>=C | D 3, C<=2)",
        "hcp 15-17, short 2+, doubletons <=1, C<=5, D<=5, H<=5, S<=5, H<=4, S<=4",
        "(H 5+ | S 5+), (hcp 6-9 | hcp 13+, tp 15+), (aces 0 | aces 4)",
        "hcp 8+, (C 6+ | D 6+), H<=4, S<=4 | hcp 15+, sp 13+",
        "aces 1 | aces 2, kings 1 | kings 3",
        "hcp 8+, H 4, S<=4 | hcp 8-10, H 4 | hcp 8-10, H 4+, S<=4 | hcp 8-10, H 4+",
        "any",
    ],
)
def test_factored_when_matches_exactly_the_same_hands(src):
    """The exported `when` is factored, not multiplied out; a consumer evaluating
    it must still admit exactly the hands the compiler proved things about."""

    c = parse_constraint(src, Env(defs={}, trump="H"))
    when = c.to_json()
    mask = c.mask()
    for i, hc in enumerate(universe()):
        assert _when_holds(when, hc) == bool(mask >> i & 1), (src, str(hc), when)


def test_a_case_a_broader_one_covers_is_not_exported():
    c = parse_constraint("hcp 8-10, H 4 | hcp 8-10, H 4+ | hcp 8+, H 4, S<=4", Env(defs={}))
    when = c.to_json()
    assert len(when["anyOf"]) == 2


def test_independent_choices_export_separately():
    """1D's two choices are two `anyOf`s beside what both share, not four cases."""
    c = parse_constraint(
        "(hcp 13-21 | hcp 11-12, r20 20+), H<=4, S<=4, (D 4+, D>=C | D 3, C<=2)", Env(defs={})
    )
    assert len(c.terms) == 4
    when = c.to_json()
    assert when["length"] == {"H": {"max": 4}, "S": {"max": 4}}
    assert [len(g["anyOf"]) for g in when["allOf"]] == [2, 2]
    assert when["allOf"][0]["anyOf"][0] == {"hcp": {"min": 13, "max": 21}}


def test_comparisons_and_notes_are_factored_like_bounds():
    """A comparison or a note every case shares is hoisted; one only some cases
    hold stays in its case."""
    c = parse_constraint('H>S, "both", (hcp 12-14 | hcp 18-19, "strong", D>C)', Env(defs={}))
    when = c.to_json()
    assert when["longer"] == [{"longer": "H", "shorter": "S"}]
    assert when["notes"] == ["both"]
    assert when["anyOf"] == [
        {"hcp": {"min": 12, "max": 14}},
        {
            "hcp": {"min": 18, "max": 19},
            "longer": [{"longer": "D", "shorter": "C"}],
            "notes": ["strong"],
        },
    ]


def test_a_case_with_a_comparison_the_broader_case_lacks_is_kept():
    """`hcp 12+, H>S` is narrower than `hcp 12+`, so it is covered and dropped; the
    other way round, a broader case is never covered by a narrower one."""
    c = parse_constraint("hcp 12+, H>S | hcp 12+", Env(defs={}))
    assert c.to_json() == {"hcp": {"min": 12}}
    c = parse_constraint("hcp 12+ | hcp 10+, H>S", Env(defs={}))
    assert len(c.to_json()["anyOf"]) == 2
