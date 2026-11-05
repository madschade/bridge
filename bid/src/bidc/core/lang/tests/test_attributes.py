"""Call-rule attributes and `system` fields: each defined once, and the parser,
the line reader and the error hints all reading the same table."""

from __future__ import annotations

import pytest

from bidc.core.lang.attributes import ATTRIBUTES, BY_WORD, PROSE_WORDS, SYSTEM_FIELDS
from bidc.core.lang.call_rule import CallRule
from bidc.core.lang.decl import parse_program
from bidc.core.lang.errors import SourceError
from bidc.core.lang.forces import Force
from bidc.core.lang.lines import read_nodes


def _rule(text: str) -> CallRule:
    program = parse_program([read_nodes(f"open\n  {text}\n", "t.bid")])
    assert program.root is not None
    (rule,) = program.root.rules
    assert isinstance(rule, CallRule)
    return rule


def test_every_word_names_one_attribute():
    words = [w for a in ATTRIBUTES for w in a.words]
    assert len(words) == len(set(words))
    assert BY_WORD["where"] is BY_WORD["if"] is BY_WORD["when"]


def test_the_prose_words_are_the_prose_attributes_and_fields():
    assert PROSE_WORDS == {"shows", "denies", "why", "instruction", "name", "summary"}


def test_inline_attributes_set_the_rule():
    rule = _rule("2C  hcp 22+  priority 3  forcing gf  agree {M}  sets strong  why The big one.")
    assert rule.when == "hcp 22+"
    assert (rule.priority, rule.force, rule.agree, rule.sets) == (
        "3",
        Force.GAME_FORCING,
        "{M}",
        {"strong"},
    )
    assert rule.why == "The big one."


def test_a_prose_attribute_takes_the_rest_of_the_line():
    rule = _rule("1NT  hcp 15-17  shows 15-17; balanced  priority 2")
    assert rule.shows == ["15-17", "balanced  priority 2"]
    assert rule.priority == ""


def test_asking_forces_an_answer():
    rule = _rule("4NT  any  asking blackwood")
    assert (rule.asking, rule.force) == ("blackwood", Force.ASKING)


@pytest.mark.parametrize(
    ("text", "message"),
    [
        ("2C  hcp 22+  forcing maybe", "unknown forcing level"),
        ("pass  priority -1  else now", "takes no value"),
        ("2C  hcp 22+  use stayman", "on a line of its own"),
    ],
)
def test_a_bad_attribute_value_is_an_error(text, message):
    with pytest.raises(SourceError, match=message):
        _rule(text)


def test_an_unknown_attribute_names_every_one():
    with pytest.raises(SourceError) as e:
        parse_program([read_nodes("open\n  2C  hcp 22+\n    colour red\n", "t.bid")])
    assert all(a.word in e.value.hint for a in ATTRIBUTES)


def test_system_fields():
    text = "system t\n  name T\n  summary A system\n    that wraps.\n  max-depth 9\n"
    program = parse_program([read_nodes(text, "t.bid")])
    assert (program.system_name, program.system_summary, program.max_depth) == (
        "T",
        "A system that wraps.",
        9,
    )
    with pytest.raises(SourceError, match="max-depth is a number"):
        parse_program([read_nodes("system t\n  max-depth deep\n", "t.bid")])
    with pytest.raises(SourceError) as e:
        parse_program([read_nodes("system t\n  colour red\n", "t.bid")])
    assert all(w in e.value.hint for w in SYSTEM_FIELDS)


def test_a_rule_reads_its_priority_as_a_number():
    assert _rule("2C hcp 22+, priority 3").priority_value() == 3
    assert _rule("2C hcp 22+").priority_value() == 0
    with pytest.raises(SourceError, match="not a number"):
        _rule("2C hcp 22+, priority {p}").priority_value()


def test_a_rule_reads_its_if_as_clauses():
    (fit, level) = _rule("2C hcp 22+, if not fit, level >=2").conditions()
    assert (fit.words, fit.negated) == (("fit",), True)
    assert (level.words, level.negated) == (("level", ">=2"), False)
    (contested,) = _rule("2C hcp 22+, if not contested").conditions()
    assert (contested.words, contested.negated) == (("contested",), True)
