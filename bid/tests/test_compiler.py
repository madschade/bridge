"""Tests for the compiler's guarantees, not for the bidding system's content.

What is worth pinning down here is that the proof obligations actually fail when
they should. A compiler whose `cover` check silently passes is worse than no
check, because it converts an unproven system into a trusted one.
"""

from __future__ import annotations

import pytest

from bidc.calls import DOUBLE, PASS, REDOUBLE, Auction, Call, parse_path
from bidc.constraints import Constraint
from bidc.decl import parse_program
from bidc.expand import compile_program
from bidc.expr import Env, parse_constraint
from bidc.hands import HandClass, n_classes, n_shapes
from bidc.lines import SourceError, read_nodes


def compile_src(src: str):
    return compile_program(parse_program([read_nodes(src, "t.bid")]))


def compile_with_expander(src: str):
    """The graph plus the expander, for assertions about recorded gaps."""
    from bidc.expand import Expander

    ex = Expander(parse_program([read_nodes(src, "t.bid")]))
    ex.run()
    return ex.graph, ex


# --- the universe ---------------------------------------------------------


def test_universe_size():
    """560 shapes, and 94,236 (shape, hcp, aces, kings) classes a real hand has."""
    assert n_shapes() == 560
    assert n_classes() == 94_236


def test_universe_holds_only_real_hands():
    """Every class has some deal behind it, and nothing a deal can be is missing."""
    from bidc.hands import universe

    seen = set(universe())
    # 13 clubs hold at most the four top honours.
    assert all(hc.hcp <= 10 for hc in seen if hc.shape == (13, 0, 0, 0))
    # Four aces need four suits.
    assert not any(hc.aces == 4 and 0 in hc.shape for hc in seen)
    # Aces and kings are part of the HCP, not extra.
    assert all(4 * hc.aces + 3 * hc.kings <= hc.hcp for hc in seen)
    # A 4-3-3-3 with all the aces and kings and nothing else.
    assert HandClass((3, 3, 3, 4), 28, 4, 4) in seen
    assert HandClass((3, 3, 3, 4), 29, 4, 4) in seen  # and a jack


def test_aces_and_kings_are_conditions():
    c = parse_constraint("aces 0 | aces 4", Env(defs={}))
    assert c.to_json() == {
        "anyOf": [{"aces": {"min": 0, "max": 0}}, {"aces": {"min": 4, "max": 4}}]
    }
    assert c.satisfiable()
    k = parse_constraint("kings 2, hcp <=6", Env(defs={}))
    assert k.satisfiable()
    assert not parse_constraint("aces 3, hcp <=11", Env(defs={})).satisfiable()


def test_team_aces_reads_partners_answer():
    """Opposite "none or all four", holding an ace means partner has none."""
    from bidc.hands import bounds

    answer = bounds(parse_constraint("aces 0 | aces 4", Env(defs={})).mask())
    assert answer.aces == (0, 4)
    env = Env(defs={}, partner=answer)
    assert str(parse_constraint("team-aces 4", env)) == "aces 4"
    assert str(parse_constraint("team-aces 3+", env)) == "aces 3+"
    # With no ace of our own, partner's answer is ambiguous: neither 2- nor 4-only.
    assert str(parse_constraint("team-aces <=2", env)) == "aces 1-2"


def test_team_aces_knows_what_the_deck_leaves():
    """Facing 15-17 that answered "none or all four", an asker whose queens and
    jacks leave partner too little for 15 without aces knows partner has all
    four. A hand the deck cannot deal opposite the answer goes whichever way
    keeps the bound simplest."""
    from bidc.hands import bounds

    nt = bounds(parse_constraint("hcp 15-17, aces 0 | hcp 15-17, aces 4", Env(defs={})).mask())
    env = Env(defs={}, partner=nt)
    four = parse_constraint("team-aces 4", env)
    some = parse_constraint("team-aces <=2", env)

    def fits(c, hc):
        return any(t.holds(hc) for t in c.terms)

    # No ace and 12 HCP of queens and jacks: partner's 15 needs an ace, so has four.
    assert fits(four, HandClass((3, 3, 3, 4), 12, 0, 0))
    assert not fits(some, HandClass((3, 3, 3, 4), 12, 0, 0))
    # No ace, two kings and a jack: partner may have none — neither rule is sure.
    assert not fits(four, HandClass((3, 3, 3, 4), 7, 0, 2))
    # One ace and no king: partner has none, so one in all.
    assert fits(some, HandClass((3, 3, 3, 4), 10, 1, 0))
    assert not fits(four, HandClass((3, 3, 3, 4), 10, 1, 0))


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


def test_support_points_exclude_the_trump_suit():
    # S5 H3 D3 C2 -> the club doubleton is worth 1, trump shortness is not counted.
    h = HandClass((2, 3, 3, 5), 10)
    assert h.support_points("S") == 11
    # With spades as a side suit, its length contributes nothing either way.
    assert h.support_points("H") == 11


def test_rule_of_20():
    h = HandClass((1, 2, 5, 5), 11)  # 5-5 in the majors
    assert h.rule_of_20() == 21


# --- constraints ----------------------------------------------------------


def test_contradiction_is_detected_symbolically():
    c = parse_constraint("hcp 15-17", Env(defs={})).conjoin(
        parse_constraint("hcp 20-21", Env(defs={}))
    )
    assert not c.satisfiable()


def test_export_matches_the_matcher_schema():
    c = parse_constraint("hcp 15-17, H<=4, S<=4, short 2+", Env(defs={}))
    assert c.to_json() == {
        "hcp": {"min": 15, "max": 17},
        "length": {"H": {"max": 4}, "S": {"max": 4}},
        "shortness": {"min": 2},
    }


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


def test_notes_are_transparent_to_proofs():
    """The matcher ignores `notes`, so the compiler must too — otherwise a rule
    would prove something the runtime cannot check."""
    plain = parse_constraint("hcp 12+", Env(defs={}))
    noted = parse_constraint('hcp 12+, note "two keycards"', Env(defs={}))
    assert plain.mask() == noted.mask()
    assert noted.to_json()["notes"] == ["two keycards"]


def test_cached_masks_agree_with_evaluating_every_hand():
    """`Constraint.mask` intersects cached per-atom masks rather than testing each
    hand class; it must yield exactly the set `Term.holds` defines."""
    from bidc.hands import universe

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


def test_suit_comparison_is_not_a_length_bound():
    """`H>S` compares two suits; `H>=5` bounds one. Same operator, and getting
    the disambiguation wrong silently changes the rule."""
    cmp_ = parse_constraint("H>S", Env(defs={}))
    assert cmp_.to_json() == {"longer": [{"longer": "H", "shorter": "S"}]}
    bound = parse_constraint("H>=5", Env(defs={}))
    assert bound.to_json() == {"length": {"H": {"min": 5}}}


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


def test_prose_wraps_even_when_a_line_starts_with_a_keyword():
    """Prose is English and will collide with every keyword eventually.

    The continuation rule is decided by position, never by the first word, so a
    sentence wrapping onto "open the higher…", "if the overcall…" or "then
    partner…" stays whole. Getting this wrong shows only as a `why` that stops
    mid-clause.
    """
    from bidc.lines import read_nodes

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
    from bidc.lines import read_nodes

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


# --- the laws of bridge ---------------------------------------------------


def test_a_bid_must_outrank_the_standing_bid():
    a = parse_path("1H")
    assert not a.is_legal(Call.bid(1, "C"))
    assert a.is_legal(Call.bid(1, "S"))


def test_double_only_acts_on_an_opponent_bid():
    assert parse_path("1H").is_legal(DOUBLE)  # LHO may double
    assert not parse_path("1H/P").is_legal(DOUBLE)  # partner may not


def test_redouble_only_acts_on_an_opponent_double():
    assert parse_path("1H/X").is_legal(REDOUBLE)
    assert not parse_path("1H").is_legal(REDOUBLE)


def test_auction_ends_on_three_passes_after_a_bid():
    assert not parse_path("1H/P/P").finished
    assert parse_path("1H/P/P/P").finished
    assert parse_path("P/P/P/P").finished
    assert not parse_path("P/P/P").finished


def test_pass_is_always_legal_until_the_auction_ends():
    assert Auction().is_legal(PASS)
    assert parse_path("7N/X/XX").is_legal(PASS)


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
    assert any(path == "1C/P/1S/P" for _, path in ex.unfinished)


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


def test_an_obligation_belongs_to_a_side_not_to_the_next_seat():
    """A forcing bid binds the bidder's *partner*, and an opponent sits between
    them.

    So the obligation has to survive that opponent's pass — otherwise `1C P 1S P`
    leaves opener looking at a forcing response with no obligation to answer it.
    A bid or double by the opponents is different: it changes the situation and
    releases us.
    """
    from bidc.calls import parse_path
    from bidc.state import Force, State

    # Our side forces; LHO passes. Partner is still obliged.
    st = State(auction=parse_path("1C/P/1S"))
    after_force = st.after(parse_path("P").calls[0], Constraint.any(), force=Force.FORCING)
    assert after_force.forces[1] is Force.FORCING
    after_pass = after_force.after(parse_path("P").calls[0], Constraint.any())
    assert after_pass.force is Force.FORCING, "a pass must not dissolve it"

    # Same position, but the opponent bids instead. The obligation is released.
    after_bid = after_force.after(parse_path("2C").calls[0], Constraint.any())
    assert after_bid.force is Force.NONE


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


# --- sharing and comprehensiveness ---------------------------------------


def test_the_graph_holds_only_calls_the_system_makes():
    """A call no hand produces is not part of the system, so it is not a node.

    The graph is the system, and a legal call outside it has no node."""
    g = compile_src(MINIMAL)
    assert {n.kind for n in g.nodes.values()} <= {"system", "opponent"}
    # 1NT and pass, not all 36 legal openings.
    assert len(g.roots) == 2
    assert len(Auction().legal_calls()) == 36


def test_the_dag_is_smaller_than_its_path_expansion(compiled):
    """Sharing is the whole point of compiling to a DAG: a subtree reached by
    several auctions is stored once. Convergence needs genuinely equal semantic
    state, which the fixture system builds on purpose (see its overcalls)."""
    from bidc.emit import emit_flat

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


# --- diagnostics ----------------------------------------------------------


def test_an_unknown_metric_names_the_alternatives():
    with pytest.raises(Exception) as e:
        parse_constraint("hpc 15+", Env(defs={}))
    assert "hpc" in str(e.value)
    # The hint has to name the real metrics, or the error is a dead end.
    assert "hcp" in e.value.hint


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


# --- the condition vocabulary is derived, not written out ------------------


def test_the_condition_vocabulary_is_read_off_the_matcher():
    """`vocabulary()` must come from `_clause`'s own patterns.

    A list written out by hand next to the match would be a second copy of the
    vocabulary with nothing keeping it honest. Asserting against a literal list
    here would just move that copy into the tests, so this asserts the
    *property* instead — every condition the matcher answers is in the list.
    """
    from bidc.situation import _ROLES, Matcher, parse_guard, vocabulary

    vocab = vocabulary()
    assert set(_ROLES) <= set(vocab)

    st = _state_with_a_call()
    for word in vocab:
        # Every listed word must be *recognised* — whether it holds in this state
        # is beside the point, an unrecognised one raises instead of answering.
        clause = f"{word} {_ARGS.get(word, '')}".strip()
        try:
            Matcher(st).match(parse_guard(clause))
        except SourceError as e:
            pytest.fail(f"{clause!r} is listed but not recognised: {e.message}")


def test_not_negates_a_condition_and_refuses_to_bind():
    from bidc.situation import Matcher, parse_guard

    st = _state_with_a_call()
    held = Matcher(st).match(parse_guard("uncontested")) is not None
    assert (Matcher(st).match(parse_guard("not uncontested")) is not None) is not held
    with pytest.raises(SourceError, match="cannot bind"):
        Matcher(st).match(parse_guard("not we-opened suit as X"))


def test_an_unknown_condition_is_offered_the_derived_list():
    """The diagnostic on a misspelling has to name real conditions, which is the
    whole reason the list exists."""
    from bidc.situation import Matcher, parse_guard, vocabulary

    with pytest.raises(SourceError) as excinfo:
        Matcher(_state_with_a_call()).match(parse_guard("partner-oppened 1-major"))
    hint = excinfo.value.hint
    assert "partner-opened" in hint
    for word in vocabulary():
        assert word in hint


#: A minimal argument for each condition that takes one, so the recognition test
#: above can form a well-shaped clause. Conditions taking no argument are absent.
_ARGS = {
    "not": "uncontested",
    "partner-opened": "any",
    "we-opened": "any",
    "they-opened": "any",
    "partner-bid": "any",
    "we-bid": "any",
    "they-overcalled": "as T",
    "their-suit": "as T",
    "other-major": "as X",
    "other-minor": "as X",
    "our-calls": ">=1",
    "our-calls-since-opening": ">=1",
    "our-calls-since-partner-entered": ">=1",
    "partner-range": "<=7",
    "competed": "0",
    "trailing-passes": "<=1",
    "partner-calls": ">=1",
    "level": ">=1",
    "depth": ">=1",
    "flag": "some-flag",
}


def _state_with_a_call():
    """A state one call deep, so conditions that read the auction have one."""
    from bidc.state import initial

    st = initial()
    return st.after(Call.bid(1, "H"), Constraint.any(), shows_suit="H")


# --- `^` : the cheapest bid in a strain ------------------------------------


def test_the_cheapest_bid_in_a_strain_depends_on_rank_not_level():
    """`^S` is the cheapest spade bid that outranks the standing bid.

    Spelling the level out instead means one rule set per level, and keying off
    `level` alone gets it wrong: over 2H a spade raise is still 2S, because
    spades outrank hearts at the same level. That is the case this exists for.
    """
    from bidc.decl import CallRule
    from bidc.expand import Expander
    from bidc.state import State

    ex = Expander(parse_program([]))

    def resolve(path: str, pattern: str) -> str | None:
        st = State(auction=parse_path(path)) if path else State(auction=Auction())
        call = ex._cheapest_in_strain(CallRule(pattern=pattern, when="", loc=None), pattern, st)
        return call.segment if call else None

    assert resolve("", "^H") == "1H"
    assert resolve("1H", "^S") == "1S"  # same level: spades outrank hearts
    assert resolve("1H", "^C") == "2C"  # clubs do not, so up a level
    assert resolve("1H/1S", "^S") == "2S"
    assert resolve("1H/1S/2H", "^S") == "2S"  # the case a `level` guard gets wrong
    assert resolve("1S/P/2S/3C", "^C") == "4C"
    # Each extra caret is one level higher — a jump rather than a simple raise.
    assert resolve("1H", "^^S") == "2S"
    assert resolve("1H/1S", "^^S") == "3S"
    # Stepping off the top is not an error: the same rule set serves lower
    # positions where the call exists.
    assert resolve("7N", "^S") is None


def test_an_unknown_strain_after_a_caret_is_an_error():
    from bidc.decl import CallRule
    from bidc.expand import Expander
    from bidc.state import State

    ex = Expander(parse_program([]))
    st = State(auction=Auction())
    call = ex._cheapest_in_strain(CallRule(pattern="^Z", when="", loc=None), "^Z", st)
    assert call is None
    assert any("not a strain" in d.message for d in ex.graph.errors)


def test_the_if_guard_vocabulary_is_also_read_off_its_matcher():
    """Same property as the `on` conditions: `expand._clause_value` answers a
    fixed vocabulary, and the diagnostic naming it must be derived from the match
    rather than typed out beside it."""
    from bidc.expand import if_vocabulary

    vocab = if_vocabulary()
    assert {"contested", "fit", "level", "depth", "role", "flag"} <= set(vocab)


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
    assert "P" not in {path for _, path in ex.unfinished}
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


def test_a_fit_belongs_to_the_side_that_agreed_it():
    """N-S agreeing spades says nothing about E-W: `fit` is read per side, like
    forcing obligations and shown suits."""
    from bidc.state import initial

    st = initial().after(Call.bid(1, "S"), Constraint.any())
    st = st.after(PASS, Constraint.any())
    st = st.after(Call.bid(2, "S"), Constraint.any(), agreed_trump="S")
    assert not st.has_fit  # West, a defender, is to call
    st = st.after(PASS, Constraint.any())
    assert st.has_fit and st.agreed_trump == "S"  # North, the opener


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


def test_positions_a_guard_can_tell_apart_never_share_a_subtree():
    """The sharing key must hold every fact a situation guard reads. With every
    promise left open, the overcaller's seat after `2S` and after `2C P 2S` used
    to get the same key — so the subtree compiled for "their suit is clubs" was
    reused under a 2S opening, takeout double of clubs and all."""
    from bidc.state import initial

    weak_two = initial().after(Call.bid(2, "S"), Constraint.any(), shows_suit="S")
    strong = initial().after(Call.bid(2, "C"), Constraint.any())
    strong = strong.after(PASS, Constraint.any())
    strong = strong.after(Call.bid(2, "S"), Constraint.any(), shows_suit="S")
    assert weak_two.role == strong.role
    assert weak_two.key() != strong.key()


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


def test_partner_range_and_undoubled_read_the_state():
    from bidc.situation import Matcher, parse_guard
    from bidc.state import initial

    narrow = initial().after(Call.bid(1, "N"), parse_constraint("hcp 15-17", Env(defs={})))
    narrow = narrow.after(PASS, Constraint.any())
    assert Matcher(narrow).match(parse_guard("partner-range <=7")) is not None
    assert Matcher(narrow).match(parse_guard("undoubled")) is not None
    wide = initial().after(Call.bid(1, "S"), parse_constraint("hcp 11-21", Env(defs={})))
    wide = wide.after(PASS, Constraint.any())
    assert Matcher(wide).match(parse_guard("partner-range <=7")) is None
    doubled = initial().after(Call.bid(1, "N"), Constraint.any()).after(DOUBLE, Constraint.any())
    assert Matcher(doubled).match(parse_guard("undoubled")) is None


def test_team_sp_reads_partner_in_the_unit_they_limited():
    """A raise promised support points; a rebid promised HCP. `team-sp` reads
    partner in whichever is narrower, and `-mid` is the median of that range."""
    from bidc.hands import Bounds

    # Promised 10-12 support points in spades, any HCP: read as support points.
    raise_ = Bounds(
        0,
        12,
        (("C", 0), ("D", 0), ("H", 0), ("S", 3)),
        (("C", 0, 30, 9), ("D", 0, 30, 9), ("H", 0, 30, 9), ("S", 10, 12, 11)),
        6,
    )
    env = Env(defs={}, trump="S", partner=raise_)
    assert parse_constraint("team-sp 25+", env).to_json() == {
        "supportPoints": {"trump": "S", "min": 15}
    }
    assert parse_constraint("team-sp-mid 25+", env).to_json() == {
        "supportPoints": {"trump": "S", "min": 14}
    }
    # Promised 13-15 HCP, support points spread wide by shortness: read as HCP.
    rebid = Bounds(
        13,
        15,
        (("C", 0), ("D", 0), ("H", 0), ("S", 4)),
        (("C", 13, 28, 16), ("D", 13, 28, 16), ("H", 13, 28, 16), ("S", 13, 28, 16)),
        14,
    )
    env = Env(defs={}, trump="S", partner=rebid)
    assert parse_constraint("team-sp 25+", env).to_json() == {
        "supportPoints": {"trump": "S", "min": 12}
    }
    assert parse_constraint("team-sp-max 25+", env).to_json() == {
        "supportPoints": {"trump": "S", "min": 10}
    }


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


def test_competition_facts_track_who_acted_since_the_opponents_came_in():
    """`competed` counts a seat's bids and doubles since the other side first
    came in; `partner-acted-since-me` says whether partner has acted since this
    seat last did. Rule sets build "decide once, again only with new
    information" out of the two."""
    from bidc.situation import Matcher, parse_guard
    from bidc.state import initial

    st = initial()
    for c in ["1H", "1S", "2H", "2S"]:  # N opens, E overcalls, S raises, W raises
        st = st.after(parse_path(c).calls[0], Constraint.any())
    # North: opened before the overcall, has not competed since.
    assert Matcher(st).match(parse_guard("competed 0")) is not None
    st = st.after(parse_path("3H").calls[0], Constraint.any())  # North competes
    st = st.after(parse_path("3S").calls[0], Constraint.any())  # East competes
    st = st.after(PASS, Constraint.any())  # South
    st = st.after(PASS, Constraint.any())  # West
    # North again: has competed (3H), and partner has only passed since.
    assert Matcher(st).match(parse_guard("competed >=1")) is not None
    assert Matcher(st).match(parse_guard("partner-acted-since-me")) is None


def test_a_game_force_lasts_until_game():
    """A later call's weaker obligation does not release a game force, nor does
    their bid; reaching game does."""
    from bidc.state import Force, initial

    any_ = Constraint.any()
    st = initial().after(Call.bid(1, "C"), any_)
    st = st.after(PASS, any_)
    st = st.after(Call.bid(2, "D"), any_, force=Force.GAME_FORCING)  # responder
    st = st.after(Call.bid(2, "S"), any_)  # their overcall
    assert st.forces[st.seat % 2] is Force.GAME_FORCING
    st = st.after(Call.bid(3, "D"), any_)  # opener's raise, no force of its own
    assert st.forces[0] is Force.GAME_FORCING
    st = st.after(PASS, any_)
    st = st.after(Call.bid(5, "D"), any_)  # game
    assert st.forces[0] is Force.NONE


def test_support_points_in_two_suits_conjoin_without_losing_hands():
    """A hand showing support points for one suit and then another is described
    by both — conjunction must keep exactly the hands that satisfy both, not
    treat the pair as a contradiction."""
    from bidc.constraints import Range, Term

    d = Constraint.of(Term(support_points=(("D", Range(10, None)),)))
    s = Constraint.of(Term(support_points=(("S", Range(14, None)),)))
    both = d.conjoin(s)
    assert both.satisfiable()
    assert both.mask() == d.mask() & s.mask()


def test_a_bid_at_game_carries_no_force_or_invitation_below_it():
    """A one-round force or an invitation on a call that is already game invites
    nothing; a slam try above game keeps its invitation, and an ask its force."""
    from bidc.state import Force, initial

    any_ = Constraint.any()
    st = initial().after(Call.bid(1, "H"), any_).after(PASS, any_)
    assert st.after(Call.bid(4, "D"), any_, force=Force.FORCING).forces[0] is Force.FORCING
    assert st.after(Call.bid(5, "D"), any_, force=Force.FORCING).forces[0] is Force.NONE
    assert st.after(Call.bid(4, "H"), any_, force=Force.INVITATIONAL).forces[0] is Force.NONE
    assert (
        st.after(Call.bid(5, "H"), any_, force=Force.INVITATIONAL).forces[0] is Force.INVITATIONAL
    )
    asked = st.after(Call.bid(5, "N"), any_, force=Force.FORCING, asking="gsf")
    assert asked.forces[0] is Force.FORCING and asked.askings[0] == "gsf"


def test_dummy_points_scale_with_trump_length():
    """A short side suit is worth what the trumps can ruff there: 5/3/1 with four
    trumps, 3/2/1 with three, nothing with two. The app's matcher counts the
    same way (the soundness invariant)."""
    # shape is (C, D, H, S)
    four = HandClass((3, 1, 4, 5), 7)  # trump H, four of them; singleton D
    three = HandClass((4, 1, 3, 5), 7)  # trump H, three; singleton D
    two = HandClass((5, 1, 2, 5), 7)  # trump H, two; singleton D
    assert four.support_points("H") == 7 + 3
    assert three.support_points("H") == 7 + 2
    assert two.support_points("H") == 7
    assert HandClass((4, 0, 3, 6), 5).support_points("H") == 5 + 3  # a void, three trumps


def _when_holds(when: dict, hc: HandClass) -> bool:
    """Evaluate an exported `when` the way a consumer does: top-level keys ANDed
    with each other, with the `anyOf` and with every `allOf` group."""

    def within(r: dict, v: int) -> bool:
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
    from bidc.hands import universe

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


def test_doubletons_counts_suits_exactly_two_long():
    """`doubletons <=1` is what separates balanced from 5-4-2-2."""
    from bidc.hands import class_index

    c = parse_constraint("short 2+, doubletons <=1, C<=5, D<=5, H<=5, S<=5", Env(defs={}))

    def holds(hc):
        return bool(c.mask() >> class_index(hc) & 1)

    assert holds(HandClass((2, 3, 3, 5), 15, 1, 1))  # 5-3-3-2
    assert holds(HandClass((3, 3, 4, 3), 15, 1, 1))  # 3-4-3-3
    assert not holds(HandClass((2, 2, 4, 5), 15, 1, 1))  # 5-4-2-2
    assert c.to_json()["doubletons"] == {"max": 1}
