"""Reading source lines: where a rule's prose ends."""

from __future__ import annotations

from bidc.core.lang.lines import read_nodes


def test_prose_wraps_even_when_a_line_starts_with_a_keyword():
    """Prose is English and will collide with every keyword eventually.

    The continuation rule is decided by position, never by the first word, so a
    sentence wrapping onto "open the higher…", "if the overcall…" or "then
    partner…" stays whole. Getting this wrong shows only as a `why` that stops
    mid-clause.
    """

    nodes = read_nodes(
        """
open
  1S  hcp 13+, S 5+
    why Five-card majors. With both majors five long,
        open the higher and rebid the other, which lets
        trump agreement come first, if partner has a choice.
    priority 1
""",
        "t.bid",
    )
    rule = nodes[0].children[0]
    why = next(c for c in rule.children if c.head == "why")
    assert why.rest.endswith("if partner has a choice.")
    assert "open the higher" in why.rest
    assert "trump agreement" in why.rest
    # The keyword-led words must not have become siblings.
    assert [c.head for c in rule.children] == ["why", "priority"]


def test_prose_still_stops_at_a_real_attribute():
    """A `why` line following an inline `shows` is a new attribute, not a wrap."""

    nodes = read_nodes(
        """
open
  1S  hcp 13+, S 5+   shows 13+ HCP
    why Because it is.
    priority 1
""",
        "t.bid",
    )
    rule = nodes[0].children[0]
    assert [c.head for c in rule.children] == ["why", "priority"]
