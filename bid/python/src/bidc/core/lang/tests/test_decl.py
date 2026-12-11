"""Parsing declarations and the call rules inside them. `import` and `replace`
are in `test_sources.py`."""

from __future__ import annotations

import pytest

from bidc.core.lang.call_rule import CallRule, Use
from bidc.core.lang.decl import parse_program
from bidc.core.lang.errors import SourceError
from bidc.core.lang.lines import read_nodes
from bidc.core.lang.program import Program
from bidc.core.lang.rule_set import RuleSet, RuleSetKind


def parse(*texts: str) -> Program:
    return parse_program([read_nodes(t, f"f{i}.bid") for i, t in enumerate(texts)])


def rules(rs: RuleSet | None) -> list[CallRule]:
    assert rs is not None
    return [r for r in rs.rules if isinstance(r, CallRule)]


# --- declarations ------------------------------------------------------------


def test_system_names_the_program():
    p = parse("system mini\n  name Mini\n")
    assert (p.system_id, p.system_name) == ("mini", "Mini")


def test_an_unknown_declaration_lists_every_one():
    with pytest.raises(SourceError) as e:
        parse("opening\n  1C  hcp 12+\n")
    for word in ("system", "import", "def", "block", "ladder", "open", "on", "replace", "extend"):
        assert word in e.value.hint


def test_a_def_may_continue_onto_the_lines_beneath_it():
    p = parse("def opening\n  hcp 13+\n  | hcp 11-12, r20 20+\n")
    assert p.defs["opening"].body == "hcp 13+ | hcp 11-12, r20 20+"


def test_a_def_needs_a_constraint():
    with pytest.raises(SourceError, match="def needs a name and a constraint"):
        parse("def opening\n")


def test_a_ladder_always_covers_and_a_block_only_when_it_says():
    p = parse(
        "ladder raise(T)\n  2{T}  {T} 3+\n"
        "block plain\n  1C  hcp 12+\n"
        "block covered\n  cover\n  1C  hcp 12+\n"
    )
    ladder, plain, covered = (p.blocks[n] for n in ("raise", "plain", "covered"))
    assert (ladder.kind, ladder.params, ladder.cover) == (RuleSetKind.LADDER, ["T"], True)
    assert (plain.kind, plain.cover) == (RuleSetKind.BLOCK, False)
    assert covered.cover


def test_every_open_adds_to_the_openings():
    p = parse("open\n  1C  hcp 12+\n", "open\n  cover\n  2C  hcp 22+\n")
    assert p.root is not None and p.root.kind is RuleSetKind.ROOT
    assert [r.pattern for r in rules(p.root)] == ["1C", "2C"]
    assert p.root.cover


def test_an_on_set_holds_its_situation_and_settings():
    p = parse(
        "on responder, partner-opened 1NT\n  cover\n  fallback\n  trump {M}\n"
        "  domain hcp 8+\n  pass  any  else\n"
    )
    (on,) = p.situations
    assert (on.kind, on.guard, on.cover, on.fallback) == (
        RuleSetKind.ON,
        "responder, partner-opened 1NT",
        True,
        True,
    )
    assert (on.trump, on.domain) == ("{M}", "hcp 8+")


def test_an_on_set_needs_a_situation():
    with pytest.raises(SourceError, match="needs a situation"):
        parse("on\n  pass  any\n")


def test_a_use_line_brings_in_a_named_set():
    p = parse("ladder raise(T)\n  2{T}  {T} 3+\nopen\n  use raise(T=H)\n  pass  any\n")
    assert p.root is not None
    use, rule = p.root.rules
    assert isinstance(use, Use) and use.invocation.name == "raise"
    assert use.invocation.args == {"T": "H"}
    assert isinstance(rule, CallRule) and rule.pattern == "pass"


# --- call rules ----------------------------------------------------------------


def test_a_convention_tag_comes_off_the_end_of_the_line():
    (rule,) = rules(parse("open\n  2D  H 5+  priority 2  @jacoby\n").root)
    assert (rule.when, rule.priority, rule.convention) == ("H 5+", "2", "jacoby")


def test_attribute_lines_may_carry_several_attributes():
    (rule,) = rules(parse("open\n  1C  hcp 12+\n    priority 2   if C != H\n").root)
    assert (rule.priority, rule.guard) == ("2", "C != H")


def test_an_attribute_line_starts_with_an_attribute():
    with pytest.raises(SourceError, match="unexpected 'soon' before 'priority'"):
        parse("open\n  1C  hcp 12+\n    soon priority 2\n")


def test_a_why_wraps_onto_the_lines_beneath_it():
    (rule,) = rules(parse("open\n  1C  hcp 12+\n    why Opens the\n      longer minor.\n").root)
    assert rule.why == "Opens the longer minor."


def test_partial_marks_a_situation_and_nothing_else():
    p = parse("on responder, partner-opened 1NT\n  partial\n  pass  any\n")
    assert p.situations[0].partial
    with pytest.raises(SourceError, match="`partial` is for an `on` situation"):
        parse("block b\n  partial\n  pass  any\n")
