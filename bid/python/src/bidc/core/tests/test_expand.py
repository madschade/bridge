"""Tests for the compiler's guarantees, not for the bidding system's content.

What is worth pinning down here is that the proof obligations actually fail when
they should. A compiler whose `cover` check silently passes is worse than no
check, because it converts an unproven system into a trusted one.
"""

# The tests read keys of exported `when`s directly: a missing one is a KeyError,
# which fails the test.
# pyright: reportTypedDictNotRequiredAccess=false

from __future__ import annotations

import pytest

from bidc.core.expand import Expander, Job, compile_program
from bidc.core.graph import Speaker
from bidc.core.lang.decl import parse_program
from bidc.core.lang.errors import SourceError
from bidc.core.lang.lines import read_nodes
from bidc.export.rows import emit_flat
from bridgetypes.auction import Auction


def compile_src(src: str):
    return compile_program(parse_program([read_nodes(src, "t.bid")]))


def compile_with_expander(src: str):
    """The graph plus the expander, for assertions about recorded gaps."""

    ex = Expander(parse_program([read_nodes(src, "t.bid")]))
    ex.run()
    return ex.graph, ex


def test_blackwood_answers_cover_by_ace_count():
    """Four answers split by aces are total and disjoint, which notes could not prove."""
    g = compile_src("""
open
  4NT  hcp 20+   priority 1
  pass  priority -1   else
on responder, partner-opened 4NT
  cover
  5C  aces 0 | aces 4
  5D  aces 1
  5H  aces 2
  5S  aces 3
on overcaller
  pass any   priority -1
on advancer
  pass any   priority -1
""")
    assert [d for d in g.errors] == []
    assert not [d for d in g.warnings if "both match" in d.message]


# --- the proof obligations ------------------------------------------------

MINIMAL = """
open
  1NT  hcp 15-17, short 2+, H<=4, S<=4
  pass any   priority -1
on overcaller
  pass any   priority -1
on advancer
  pass any   priority -1
"""


def test_a_clean_system_compiles_without_diagnostics():
    g = compile_src(MINIMAL)
    assert g.errors == []


def test_cover_fails_with_a_witness_hand():
    g = compile_src("""
open
  cover
  1NT  hcp 15-17, short 2+, H<=4, S<=4
  pass hcp <=10
on overcaller
  pass any   priority -1
on advancer
  pass any   priority -1
""")
    errs = [d for d in g.errors if "cover" in d.message]
    assert errs, "a gap between 11 and 14 HCP should fail `cover`"
    assert "hcp" in errs[0].hint or "example" in errs[0].hint


def test_else_too_narrow_is_an_error():
    g = compile_src("""
open
  1NT  hcp 15-17, short 2+, H<=4, S<=4
  pass hcp <=10
    else
on overcaller
  pass any   priority -1
on advancer
  pass any   priority -1
""")
    assert [d for d in g.errors if "too narrow" in d.message]


def test_else_overlapping_a_peer_is_an_error():
    g = compile_src("""
open
  1NT  hcp 15-17, short 2+, H<=4, S<=4
  pass hcp <=20
    else
on overcaller
  pass any   priority -1
on advancer
  pass any   priority -1
""")
    assert [d for d in g.errors if "overlaps a sibling" in d.message]


def test_a_self_contradictory_rule_is_an_error():
    """A constraint no hand can satisfy is an authoring bug wherever it appears —
    no position can rescue `hcp 15-17, hcp 20-21`."""
    g = compile_src("""
open
  1NT  hcp 15-17, short 2+, H<=4, S<=4
  pass any   priority -1
on responder, partner-opened 1NT, our-first-turn, uncontested
  2C   hcp 8-9, hcp 20-21
  pass any   priority -1
on overcaller
  pass any   priority -1
on advancer
  pass any   priority -1
""")
    assert [d for d in g.errors if "no hand can satisfy" in d.message]


def test_a_rule_the_seat_cannot_hold_is_skipped_not_reported():
    """Satisfiable in itself but impossible for *this* seat is ordinary, not a bug.

    One rule set serves many positions, and the hands reaching them differ — just
    as a two-level bid is simply unavailable once the auction is higher. Reporting
    it would bury the author in noise about rules that are working correctly.
    What matters is whether the skip leaves hands with no call, and `cover` is the
    check for that.
    """
    g = compile_src("""
open
  1NT  hcp 15-17, short 2+, H<=4, S<=4
  pass any   priority -1
on responder, partner-opened 1NT, our-first-turn, uncontested
  2C   hcp 8+
  pass any   priority -1
on opener, we-opened 1NT, our-calls 1, uncontested
  2D   hcp 20-21
  pass any   priority -1   else
on overcaller
  pass any   priority -1
on advancer
  pass any   priority -1
""")
    # Opener showed 15-17, so the 20-21 rebid can never apply. No node, no noise.
    assert g.errors == []
    assert not any(n.call.segment == "2D" for n in g.nodes.values())


def test_the_skip_still_has_to_leave_every_hand_a_call():
    """Skipping an impossible rule is fine; skipping it into a coverage hole is
    not, and `cover` is what says so."""
    g = compile_src("""
open
  1NT  hcp 15-17, short 2+, H<=4, S<=4
  pass any   priority -1
on responder, partner-opened 1NT, our-first-turn, uncontested
  2C   hcp 8+
  pass any   priority -1
on opener, we-opened 1NT, our-calls 1, uncontested
  cover
  2D   hcp 20-21
  2H   hcp 15-16
on overcaller
  pass any   priority -1
on advancer
  pass any   priority -1
""")
    assert [d for d in g.errors if "cover" in d.message]


def test_ambiguity_at_equal_priority_is_reported():
    g = compile_src("""
open
  1H   hcp 13+, H 5+
  1S   hcp 13+, S 5+
  pass hcp <=12
on overcaller
  pass any   priority -1
on advancer
  pass any   priority -1
""")
    assert [d for d in g.warnings if "both match" in d.message]


def test_priority_settles_an_intended_overlap():
    g = compile_src("""
open
  1H   hcp 13+, H 5+   priority 1
  1S   hcp 13+, S 5+   priority 0
  pass hcp <=12
on overcaller
  pass any   priority -1
on advancer
  pass any   priority -1
""")
    assert not [d for d in g.warnings if "both match" in d.message]


# --- situation dispatch ---------------------------------------------------

DISPATCH = """
open
  1H  hcp 13+, H 5+, H>=S
  1S  hcp 13+, S 5+, S>H
  pass any   priority -1

on responder, partner-opened 1-major as M, our-first-turn, uncontested
  2{M}  hcp 6-9, {M} 3+   agree {M}
  pass  any   priority -1

on anyone, not-forcing
  pass any   priority -1

on overcaller
  pass any   priority -1
on advancer
  pass any   priority -1
"""


def test_one_situation_serves_every_position_it_describes():
    """The point of dispatching on state: a rule set written once applies
    wherever the situation holds, with no rule naming it."""
    g = compile_src(DISPATCH)
    paths = {n.sample_path for n in g.nodes.values()}
    # The same `on responder, partner-opened 1-major` set produced both raises.
    assert "1H/P/2H" in paths
    assert "1S/P/2S" in paths


def test_a_binding_substitutes_into_calls_and_prose():
    """`as M` binds the suit, so `2{M}` and `{M:name}` both resolve."""
    g = compile_src(DISPATCH)
    by_path = {n.sample_path: n for n in g.nodes.values()}
    assert by_path["1H/P/2H"].call.segment == "2H"
    assert by_path["1S/P/2S"].call.segment == "2S"


def test_an_undescribed_position_emits_no_node():
    """Where no situation applies, nothing is written and the gap is recorded.

    A placeholder `pass` node would ship a guess as advice and turn the one
    diagnostic that locates missing work into something indistinguishable from
    content.
    """
    g, ex = compile_with_expander("""
open
  1C  hcp 13+, C 3+
  pass any   priority -1
on responder, partner-opened 1-minor as m, our-first-turn, uncontested
  1S  hcp 6+, S 4+   forcing forcing
  pass hcp <=5   priority -1
on overcaller
  pass any   priority -1
on advancer
  pass any   priority -1
""")
    # Opener's rebid is undescribed, so `1C/P/1S/P` has no children at all, and
    # the position is on the gap list. Those two facts are the property; there is
    # nothing to check in the prose, and checking prose would make a `shows`
    # string load-bearing.
    by_path = {n.sample_path: n for n in g.nodes.values()}
    assert by_path["1C/P/1S/P"].children == []
    assert any(path == "1C/P/1S/P" for path in (g.path for g in ex.records.gaps))


def test_a_gap_after_a_forcing_call_is_ranked_first():
    """Both are gaps, but an auction cannot legitimately end on a forcing bid, so
    that one has to be the first thing the report shows."""
    g, _ex = compile_with_expander("""
open
  1C  hcp 13+, C 3+
  pass any   priority -1
on responder, partner-opened 1-minor as m, our-first-turn, uncontested
  1S  hcp 6+, S 4+   forcing forcing
  1NT hcp 6+, S <=3
  pass hcp <=5   priority -1
on overcaller
  pass any   priority -1
on advancer
  pass any   priority -1
""")
    report = next(d.message for d in g.warnings if "have no rule" in d.message)
    lines = [ln.strip() for ln in report.splitlines()]
    forcing_at = next(i for i, ln in enumerate(lines) if "forcing" in ln)
    others = [i for i, ln in enumerate(lines) if "turn" in ln and "forcing" not in ln]
    assert others, "the fixture should also produce a non-forcing gap"
    assert forcing_at < min(others)


def test_the_gap_report_names_the_situation_to_write():
    """A count is not actionable; the signature is what an `on` guard must say."""
    g, _ = compile_with_expander("""
open
  1H  hcp 13+, H 5+
  pass any   priority -1
on responder, partner-opened 1-major as M, our-first-turn, uncontested
  2{M}  hcp 6-9, {M} 3+   agree {M}
  pass  any   priority -1
on overcaller
  pass any   priority -1
on advancer
  pass any   priority -1
""")
    report = next(d.message for d in g.warnings if "have no rule" in d.message)
    assert "opener" in report
    assert "with a fit" in report
    assert "turn 2" in report


def test_two_equally_specific_situations_are_ambiguous():
    """File order is not a bidding rule, so the compiler refuses to choose."""
    g = compile_src("""
open
  1H  hcp 13+, H 5+
  pass any   priority -1
on responder, uncontested
  2H  hcp 6+, H 3+
on responder, our-first-turn
  2H  hcp 6+, H 3+
on overcaller
  pass any   priority -1
on advancer
  pass any   priority -1
""")
    assert [d for d in g.errors if "equally specifically" in d.message]


def test_the_most_specific_situation_wins():
    """More conditions means more specific, so a competitive rule set takes
    precedence over the general one without being told to."""
    g = compile_src("""
open
  1H  hcp 13+, H 5+
  pass any   priority -1
on responder, uncontested, not-forcing
  2H  hcp 6+, H 3+   agree H
  pass any  priority -1
on responder, partner-opened 1-major as M, our-first-turn, uncontested
  3{M}  hcp 10+, {M} 3+   agree {M}
  pass any  priority -1
on anyone, not-forcing
  pass any  priority -1
on overcaller
  pass any   priority -1
on advancer
  pass any   priority -1
""")
    assert g.errors == []
    paths = {n.sample_path for n in g.nodes.values()}
    # The four-clause situation won, so responder's raise is the jump.
    assert "1H/P/3H" in paths
    assert "1H/P/2H" not in paths


# Two weak-two openings, only one of them tagged.
TAGGED = """
open
  cover
  2H  hcp 5-10, H 6   priority 2   @weak
  2S  hcp 5-10, S 6   priority 1
  pass  priority -1   else
on responder, partner-opened @weak as T
  cover
  3{T}  {T} 3+   priority 1
  pass  priority -1   else
on responder
  cover
  2NT  hcp 15+   priority 1
  pass  priority -1   else
on overcaller
  pass any   priority -1
"""


def test_a_guard_names_a_call_by_its_rules_tag():
    """`partner-opened @weak` holds after the tagged 2H only: the untagged 2S
    falls to the less specific situation."""
    g = compile_src(TAGGED)
    assert g.errors == []
    roots = {g.nodes[i].call.segment: g.nodes[i] for i in g.roots}

    def responses(opening: str) -> set[str]:
        (after_pass,) = roots[opening].children
        return {g.nodes[i].call.segment for i in g.nodes[after_pass].children}

    assert responses("2H") == {"3H", "P"}
    assert responses("2S") == {"2N", "P"}


def test_a_guard_naming_a_tag_no_rule_carries_is_an_error():
    g = compile_src(TAGGED.replace("partner-opened @weak", "partner-opened @waek"))
    (err,) = [d for d in g.errors if "tagged" in d.message]
    assert err.message == "no rule is tagged @waek"
    assert err.hint == "did you mean @weak?"


def test_a_tag_no_guard_reads_leaves_the_state_unchanged():
    """Only tags a guard names are recorded, so tagging a rule nothing reads
    changes no node id."""
    src = """
open
  cover
  1H  hcp 13+, H 5+   priority 1TAG
  pass  priority -1   else
on responder, partner-opened 1-major as M
  cover
  2{M}  hcp 6+, {M} 3+   priority 1
  pass  priority -1   else
on overcaller
  pass any   priority -1
"""
    plain = compile_src(src.replace("TAG", ""))
    tagged = compile_src(src.replace("TAG", "   @five-card-major"))
    assert plain.errors == tagged.errors == []
    assert len(plain.nodes) > 3
    assert set(plain.nodes) == set(tagged.nodes)


# --- sharing and comprehensiveness ---------------------------------------


def test_the_graph_holds_only_calls_the_system_makes():
    """A call no hand produces is not part of the system, so it is not a node.

    The graph is the system, and a legal call outside it has no node."""
    g = compile_src(MINIMAL)
    assert {n.kind for n in g.nodes.values()} <= set(Speaker)
    counts = g.counts()
    assert counts.system + counts.opponent == len(g.nodes)
    assert counts.system == sum(1 for n in g.nodes.values() if n.kind is Speaker.SYSTEM)
    # 1NT and pass, not all 36 legal openings.
    assert len(g.roots) == 2
    assert len(Auction().legal_calls()) == 36


def test_the_dag_is_smaller_than_its_path_expansion(compiled):
    """Sharing is the whole point of compiling to a DAG: a subtree reached by
    several auctions is stored once. Convergence needs genuinely equal semantic
    state, which the fixture system builds on purpose (see its overcalls)."""

    g = compiled
    rows, truncated = emit_flat(g)
    assert truncated is None
    assert g.reused > 0
    assert len(g.nodes) < len(rows)


def test_deck_size_bounds_what_a_seat_can_hold():
    """Opposite a 15+ opening a seat cannot hold more than 25, so `cover` must
    not demand a rule for a 30-count — but it must still demand one for 25."""

    def responder(top: int):
        return compile_src(f"""
open
  1NT  hcp 15-17, short 2+, H<=4, S<=4
  pass  priority -1   else
on responder, partner-opened 1NT
  cover
  3NT  hcp 10-{top}
  pass hcp <=9
    else
on overcaller
  pass any   priority -1
on advancer
  pass any   priority -1
""")

    covered = responder(25)
    assert any(n.sample_path == "1N/P/3N" for n in covered.nodes.values()), "position reached"
    assert [d for d in covered.errors if "cover" in d.message] == []
    # The control: one HCP short of what the deck allows is a real hole.
    short = responder(24)
    assert any("cover" in d.message for d in short.errors)


def test_a_call_shows_only_the_hands_a_higher_priority_sibling_leaves():
    """1C is written as 12+, but 15-17 opens 1NT, so a 1C opener never holds
    15-17 and its rebids need not cover it. A rule can be written broadly and
    leave the carve-out to `priority`."""
    g = compile_src("""
open
  1NT  hcp 15-17   priority 1
  1C   hcp 12+
  pass  priority -1   else
on responder, partner-opened 1-minor
  1H  any
on overcaller
  pass any   priority -1
on advancer
  pass any   priority -1
on opener, we-opened 1-minor, our-calls 1
  cover
  1NT  hcp 12-14
  2NT  hcp 18+
""")
    assert any(n.sample_path == "1C/P/1H/P/2N" for n in g.nodes.values()), "position reached"
    assert [d for d in g.errors if "cover" in d.message] == []


def test_a_call_a_higher_priority_sibling_always_takes_is_reported():
    """A rule whose every hand goes to a higher-priority call is never made:
    no node, and a warning naming what takes it."""
    g = compile_src("""
open
  1NT  hcp 15+   priority 1
  1C   hcp 15-17
  pass  priority -1   else
""")
    assert not any(n.sample_path == "1C" for n in g.nodes.values())
    assert any("1C is never chosen" in d.message and "1N" in d.message for d in g.warnings)


def test_a_note_is_only_text():
    """A note is for people and matches every hand, like any other text. A
    higher-priority call told apart from a lower one only by a note takes all
    its hands, and the compiler says so."""
    g = compile_src("""
open
  1C  hcp 12+, note "one ace"   priority 1
  1D  hcp 12+, note "two aces"
  pass  priority -1   else
""")
    assert not any(n.sample_path == "1D" for n in g.nodes.values())
    assert any("1D is never chosen" in d.message for d in g.warnings)


def test_where_honours_are_is_proved_exactly():
    """The Grand Slam Force's answers split by how many of the top trump honours
    the hand holds: proved over the refined universe, total and disjoint."""
    g = compile_src("""
open
  2C  hcp 22+   priority 1
  pass  priority -1   else
on responder, partner-opened 2C
  cover
  7S  top S 2+   priority 2
  6S  top S <=1   priority 1
on overcaller
  pass any   priority -1
on advancer
  pass any   priority -1
""")
    assert [d for d in g.errors] == []
    assert not [d for d in g.warnings if "never chosen" in d.message]
    assert {n.sample_path for n in g.nodes.values()} >= {"2C/P/7S", "2C/P/6S"}
    # A cover that misses a holding names it, honours and all.
    bad = compile_src("""
open
  2C  hcp 22+   priority 1
  pass  priority -1   else
on responder, partner-opened 2C
  cover
  7S  top S 2+
on overcaller
  pass any   priority -1
on advancer
  pass any   priority -1
""")
    gap = next(d for d in bad.errors if "cover" in d.message)
    assert "S:" in gap.hint or "no A/K/Q" in gap.hint


def test_a_cycle_in_use_is_reported_not_hung():
    g = compile_src("""
open
  1H  hcp 13+, H 5+
  pass hcp <=12   priority -1
on responder, partner-opened 1-major as M, our-first-turn, uncontested
  use a
block a
  use b
block b
  use a
on overcaller
  pass any   priority -1
on advancer
  pass any   priority -1
""")
    assert [d for d in g.errors if "cycle" in d.message]


IF_BASE = """
open
  1H  hcp 13+, H 5+
  pass hcp <=12   priority -1
on overcaller
  pass any   priority -1
on advancer
  pass any   priority -1
on responder, partner-opened 1-major as M
"""


def test_an_if_tests_the_same_conditions_as_an_on():
    """`if` reads the situation conditions: 2S only where partner opened at
    the one level, uncontested."""
    g = compile_src(IF_BASE + "  2S  hcp 10+   if uncontested, level <=1, not they-showed S\n")
    (one_h,) = (g.nodes[i] for i in g.roots if g.nodes[i].call.segment == "1H")
    responses = {g.nodes[i].call.segment for i in g.nodes[one_h.children[0]].children}
    assert responses == {"2S"}


def test_an_unknown_if_condition_is_an_error():
    g = compile_src(IF_BASE + "  2S  hcp 10+   if uncontestd\n")
    assert any("unknown `if` condition 'uncontestd'" in d.message for d in g.errors)


def test_an_if_cannot_bind_a_name():
    g = compile_src(IF_BASE + "  2S  hcp 10+   if fit as F\n")
    assert any("cannot bind" in d.message for d in g.errors)


def test_an_if_guard_can_compare_suit_rank():
    """`{V} > {O}` compares rank, C < D < H < S — what decides whether a new
    suit is a reverse. A rule whose rank guard fails is skipped like any other."""
    g = compile_src(
        """
open
  cover
  1D  hcp 12+   priority 1
  1H  hcp 0-11
on overcaller
  pass any   priority -1
on responder, partner-opened 1-suit as O
  2S  any   priority 1   if S > {O}
  2C  any   priority 1   if C > {O}
  pass any   priority -1   else
"""
    )
    paths = {n.sample_path for n in g.nodes.values()}
    assert "1D/P/2S" in paths and "1H/P/2S" in paths
    assert "1D/P/2C" not in paths and "1H/P/2C" not in paths
    assert not g.errors


def test_a_pass_before_anyone_opens_ends_the_tree_without_a_gap():
    """Opening does not depend on earlier passes, so `P` is the root again from
    the next seat: no subtree under it, and not reported as a gap."""
    g, ex = compile_with_expander(
        """
open
  cover
  1S  hcp 12+
  pass  priority -1   else
"""
    )
    passed = [n for n in g.nodes.values() if n.sample_path == "P"]
    assert len(passed) == 1 and passed[0].children == []
    assert "P" not in {path for path in (g.path for g in ex.records.gaps)}
    assert not any(n.sample_path.startswith("P/") for n in g.nodes.values())


TEAM = """
open
  cover
  1S  hcp 12+, S 5+   priority 1
  pass  priority -1   else
on overcaller
  pass any   priority -1
on responder
  4S   team-hcp 25+, team S 8+   priority 3
  2S   team-hcp-max 25+, team S 8+   priority 2
  3NT  team-hcp 50+   priority 1
  pass  priority -1   else
"""


def test_team_metrics_resolve_against_what_partner_has_shown():
    """`team-hcp 25+` opposite a 12+ opening is `hcp 13+`; `team S 8+` opposite
    five spades is `S 3+`; the `-max` form reads partner's ceiling instead. Only
    plain bounds reach the graph."""
    g = compile_src(TEAM)
    by_path = {n.sample_path: n for n in g.nodes.values()}
    game = by_path["1S/P/4S"].when.to_json()
    assert game["hcp"] == {"min": 13}
    assert game["length"] == {"S": {"min": 3}}
    # Partner's ceiling is 37 here, so `team-hcp-max 25+` is no floor at all.
    assert "hcp" not in by_path["1S/P/2S"].when.to_json()


def test_a_team_total_partner_already_rules_out_is_skipped_not_an_error():
    """`team-hcp 50+` is no hand opposite 12-37: the rule does not apply here,
    which is not an authoring mistake."""
    g = compile_src(TEAM)
    assert "1S/P/3N" not in {n.sample_path for n in g.nodes.values()}
    assert not g.errors


def test_team_metrics_need_a_position():
    with pytest.raises(SourceError, match="needs a position"):
        compile_src("def strong  team-hcp 25+\nopen\n  1S  strong\n")


def test_a_set_without_cover_that_leaves_hands_out_is_reported():
    """No `cover` means the set may be incomplete, not that it may be silently
    incomplete: the positions where it leaves hands without a call are reported."""
    g = compile_src(
        """
open
  cover
  1S  hcp 12+
  pass  priority -1   else
on overcaller
  pass any   priority -1
on responder
  2S  hcp 6-9
"""
    )
    partial = [d for d in g.warnings if "leave some hands without a call" in d.message]
    assert len(partial) == 1
    assert "responder" in partial[0].message


FALLBACK = """
open
  1S  hcp 12+, S 5+   priority 1
  1NT  hcp 0-11   priority 0
on overcaller
  pass any   priority -1
on responder, partner-opened 1-major as M
  2S  any
on responder
  fallback
  3NT  any
"""


def test_a_fallback_situation_applies_only_where_nothing_specific_does():
    """A general principle never outranks a written agreement, however many
    clauses each has: `fallback` sets are tried only when no other matches."""
    g = compile_src(FALLBACK)
    paths = {n.sample_path for n in g.nodes.values()}
    assert "1S/P/2S" in paths and "1S/P/3N" not in paths  # the specific set
    assert "1N/P/3N" in paths  # nothing specific: the fallback
    assert not g.errors


def test_stayman_is_answered_at_the_cheapest_level():
    """Regression: opener answered 1NT-2C at the three level, because the answer
    sets were split by the standing level and 2C is already at the two level."""
    g = compile_src(
        """
open
  1N  any   priority 1
on overcaller
  pass any   priority -1
on responder, partner-opened 1NT
  2C  any
    asking stayman
on opener, asking stayman
  cover
  ^H  H 4+   priority 2
  ^S  S 4+, H<=3   priority 2
  ^D  H<=3, S<=3
    else
"""
    )
    answers = {
        n.sample_path
        for n in g.nodes.values()
        if n.sample_path.startswith("1N/P/2C/P/") and n.sample_path.count("/") == 4
    }
    assert answers == {"1N/P/2C/P/2H", "1N/P/2C/P/2S", "1N/P/2C/P/2D"}


def test_an_else_is_dead_only_if_unreachable_everywhere():
    """A general rule set serves many positions; its catch-all may be needed at
    some and not others. Only an `else` no position ever reaches is reported."""
    src = """
open
  1S  hcp 12+, S 5+   priority 1
  1NT  hcp 0-11   priority 0
on overcaller
  pass any   priority -1
on responder
  4S  any   priority 1
  pass  priority -1   else
"""
    g = compile_src(src)
    assert any("unreachable everywhere" in d.message for d in g.warnings)
    g = compile_src(src.replace("4S  any", "4S  hcp 10+"))
    assert not any("unreachable" in d.message for d in g.warnings)


def test_a_job_compiles_only_its_prefix_and_what_is_below_it():
    """A job follows its prefix one call at a time, and with no budget left
    leaves every position below to jobs of their own."""
    program = parse_program([read_nodes(MINIMAL, "t.bid")])
    ex = Expander(program, Job(prefix=("1N",), budget=0))
    ex.expand_root()
    assert [ex.graph.nodes[i].call.segment for i in ex.graph.roots] == ["1N"]
    assert ex.target is not None and ex.target.auction.path == "1N"
    assert ex.delegated == ["1N/P"]

    root = Expander(program, Job(no_recurse=True))
    root.expand_root()
    assert all(not root.graph.nodes[i].children for i in root.graph.roots)
    assert root.target is not None and root.target.depth == 0


# --- `partial`: hands a situation leaves fall to the fallback ----------------

PARTIAL = """
open
  1NT  hcp 15-17   priority 1
  pass  priority -1   else
on overcaller
  pass any   priority -1
on advancer
  pass any   priority -1
on responder, partner-opened 1NT
  partial
  3C  C 6+, hcp 10+   priority 2
  pass  priority -1   else
    shows the situation's pass
on anyone, partner-opened 1NT
  fallback
  3NT  hcp 10+   priority 1
  2NT  hcp 8-9
  pass  priority -1   else
    shows the fallback's pass
"""


def _responder_calls(g):
    """The nodes at 1NT P, by call."""
    [nt] = [g.nodes[i] for i in g.roots if g.nodes[i].call.segment == "1N"]
    [p] = [g.nodes[i] for i in nt.children]
    return {g.nodes[i].call.segment: g.nodes[i] for i in p.children}


def test_a_partial_situation_leaves_its_other_hands_to_the_fallback():
    g = compile_src(PARTIAL)
    assert not g.errors
    calls = _responder_calls(g)
    assert set(calls) == {"3C", "3N", "2N", "P"}
    # The situation's calls first, then the fallback's, then one catch-all.
    order = sorted(calls, key=lambda c: -(calls[c].priority or 0))
    assert order == ["3C", "3N", "2N", "P"]
    assert calls["3N"].situation_loc == "t.bid:14"
    assert calls["P"].promises == ["the situation's pass"]


def test_without_partial_the_fallback_is_not_consulted():
    g = compile_src(PARTIAL.replace("  partial\n", ""))
    assert set(_responder_calls(g)) == {"3C", "P"}


def test_a_partial_situation_with_no_fallback_stands_alone():
    src = PARTIAL[: PARTIAL.index("on anyone, partner-opened 1NT")]
    calls = _responder_calls(compile_src(src))
    assert set(calls) == {"3C", "P"}
    assert (calls["3C"].priority, calls["P"].priority) == (2, -1)


def test_a_call_the_situation_has_is_its_own():
    """The fallback's 2NT is left out: 2NT means what the situation says."""
    g = compile_src(PARTIAL.replace("  3C  C 6+, hcp 10+   priority 2\n", "  2NT  hcp 7\n"))
    calls = _responder_calls(g)
    assert calls["2N"].situation_loc == "t.bid:9"
    assert str(calls["2N"].when) == "hcp 7"


def test_cover_on_the_fallback_counts_the_situations_calls():
    covered = PARTIAL.replace("  fallback\n", "  fallback\n  cover\n")
    assert not compile_src(covered).errors
    bare = covered.replace("  pass  priority -1   else\n    shows the fallback's pass\n", "")
    bare = bare.replace("  pass  priority -1   else\n    shows the situation's pass\n", "")
    [error] = [d for d in compile_src(bare).errors if "`cover` fails" in d.message]
    assert "partner-opened 1NT" in error.message and "fallback" not in error.message
