"""`Records`: what a walk notes, merged across walks and reported at the end."""

from __future__ import annotations

from bidc.core.graph import Level
from bidc.core.lang.call_rule import CallRule
from bidc.core.lang.errors import Loc
from bidc.core.lang.rule_set import RuleSet, RuleSetKind
from bidc.core.records import Gap, Records
from bridgetypes.calls import PASS, parse_call

_RULE = CallRule("2C", "hcp 22+", Loc("t.bid", 3))
_ELSE = CallRule("pass", "", Loc("t.bid", 4), is_else=True)
_SET = RuleSet("answers", [], [], Loc("t.bid", 1), RuleSetKind.BLOCK)


def test_a_gap_is_noted_once_per_position():
    r = Records()
    r.gap(Gap("responder, turn 1", "1C/P", "p1"))
    r.gap(Gap("responder, turn 1", "1D/P", "p1"))
    assert [g.path for g in r.gaps] == ["1C/P"]
    assert r.has_gap("p1")


def test_absorb_keeps_the_first_example_and_adds_the_rest():
    a, b = Records(), Records()
    a.left_hands(_SET, "1C", 0b1)
    b.left_hands(_SET, "1D", 0b10)
    b.left_hands(_SET, "1H", 0b10)
    a.unchosen(_RULE, parse_call("2C"), "1C", ["2N"])
    b.chosen(_RULE, parse_call("2C"), "1D")
    a.else_seen(_ELSE, PASS, "1C", needed=False)
    b.else_seen(_ELSE, PASS, "1D", needed=True)
    b.gap(Gap("opener, turn 2", "1D/P/1H/P", "p2"))
    b.depth_capped.append("1S/P")

    a.absorb(b)

    (partial,) = a.partial.values()
    assert (partial.positions, partial.path, partial.left) == (3, "1C", 0b1)
    (use,) = a.rules.values()
    assert (use.path, use.taken_by, use.chosen) == ("1C", ["2N"], True)
    (e,) = a.elses.values()
    assert (e.path, e.needed) == ("1C", True)
    assert [g.position for g in a.gaps] == ["p2"]
    assert a.depth_capped == ["1S/P"]


def test_the_report_names_rules_never_chosen_and_elses_never_needed():
    r = Records()
    r.unchosen(_RULE, parse_call("2C"), "1C", ["2N"])
    r.else_seen(_ELSE, PASS, "1C", needed=False)
    r.depth_capped.append("1S/P")
    never, unneeded, capped = r.report(max_depth=40)
    assert never.level is Level.WARNING and "2C is never chosen" in never.message
    assert "(2N)" in never.message and never.loc == _RULE.loc
    assert unneeded.level is Level.WARNING and "`else` on P" in unneeded.message
    assert capped.level is Level.INFO and "max-depth 40" in capped.message
