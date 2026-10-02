"""Tests for the compiler's guarantees, not for the bidding system's content.

What is worth pinning down here is that the proof obligations actually fail when
they should. A compiler whose `cover` check silently passes is worse than no
check, because it converts an unproven corpus into a trusted one.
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


def test_universe_matches_the_audit():
    """560 shapes x 38 HCP values. The existing corpus audit uses the same
    number, so a mismatch here would mean one of the two is wrong."""
    assert n_shapes() == 560
    assert n_classes() == 21_280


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
    """`handMatches` ANDs the top-level fields with `anyOf`, so a factor shared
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


def test_suit_comparison_is_not_a_length_bound():
    """`H>S` compares two suits; `H>=5` bounds one. Same operator, and getting
    the disambiguation wrong silently changes the rule."""
    cmp_ = parse_constraint("H>S", Env(defs={}))
    assert cmp_.to_json() == {"longer": [{"longer": "H", "shorter": "S"}]}
    bound = parse_constraint("H>=5", Env(defs={}))
    assert bound.to_json() == {"length": {"H": {"min": 5}}}


def test_only_metrics_the_matcher_evaluates_are_expressible():
    """The soundness invariant: nothing can narrow the compile-time mask that
    the TypeScript matcher cannot also evaluate.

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

    The continuation rule is decided by position, never by the first word. An
    earlier version checked the word and silently dropped the rest of any
    sentence beginning "open the higher…", "if the overcall…", "then partner…".
    The only symptom was a `why` that stopped mid-clause.
    """
    from bidc.lines import read_nodes

    nodes = read_nodes(
        """
open
  1S  hcp 13+, S 5+
    why Five-card majors. With both majors five long,
        open the higher and rebid the other, which lets
        trump agreement come first, if partner has a choice.
    then pass-out
""",
        "t.bid",
    )
    rule = nodes[0].children[0]
    why = next(c for c in rule.children if c.head == "why")
    assert why.rest.endswith("if partner has a choice.")
    assert "open the higher" in why.rest
    assert "trump agreement" in why.rest
    # The keyword-led words must not have become siblings.
    assert [c.head for c in rule.children] == ["why", "then"]


def test_prose_still_stops_at_a_real_attribute():
    """A `why` line following an inline `shows` is a new attribute, not a wrap."""
    from bidc.lines import read_nodes

    nodes = read_nodes(
        """
open
  1S  hcp 13+, S 5+   shows 13+ HCP
    why Because it is.
    then pass-out
""",
        "t.bid",
    )
    rule = nodes[0].children[0]
    assert [c.head for c in rule.children] == ["why", "then"]


def test_compiled_prose_is_never_truncated(sayc):
    """Across the real system: every `why` ends in sentence punctuation.

    A truncated sentence is the only visible symptom of a line-reader bug, so it
    is worth asserting over the whole corpus rather than on one example.
    """
    bad = [
        (n.sample_path, n.why[-40:])
        for n in sayc.nodes.values()
        if n.why and not n.why.rstrip().endswith((".", "!", "?", ":"))
    ]
    assert not bad, f"prose stops mid-sentence: {bad[:3]}"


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
    then pass-out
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
    then pass-out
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
    then pass-out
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
    then pass-out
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
    then pass-out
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
    then pass-out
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

    An earlier version emitted a `pass` node instead. That shipped a guess as
    advice, more than doubled the graph, and turned the one diagnostic that
    locates missing work into something indistinguishable from content.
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
    g, ex = compile_with_expander("""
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
    leaves opener looking at a forcing response with no obligation to answer it,
    which is the defect that let the old data pass out a forcing bid. A bid or
    double by the opponents is different: it changes the situation and releases us.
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

    The graph is the system; explaining a call outside it is a lookup against
    the `wrong` pattern table, which answers for any position without storing
    anything per position."""
    g = compile_src(MINIMAL)
    assert {n.kind for n in g.nodes.values()} <= {"system", "opponent"}
    # 1NT and pass, not all 36 legal openings.
    assert len(g.roots) == 2
    assert len(Auction().legal_calls()) == 36


def test_the_dag_is_smaller_than_its_path_expansion():
    """Sharing is the whole point of compiling to a DAG: a subtree reached by
    several auctions is stored once. Measured on the real system, because
    convergence needs genuinely equal semantic state, which a two-bid toy does
    not produce."""
    from bidc.emit import emit_flat

    from .conftest import compile_sayc

    g = compile_sayc()
    rows, truncated = emit_flat(g)
    assert truncated is None
    assert g.reused > 0
    assert len(g.nodes) < len(rows)


def test_deck_size_bounds_what_a_seat_can_hold():
    """Opposite a 15+ opening a seat cannot hold more than 25, so `cover` must
    not demand a rule for a 30-count."""
    g = compile_src("""
open
  1NT  hcp 15-17, short 2+, H<=4, S<=4   then resp
  pass hcp <=14
    else
    then pass-out
block resp
  cover
  3NT  hcp 10-25
  pass hcp <=9
    else
    then pass-out
on overcaller
  pass any   priority -1
on advancer
  pass any   priority -1
""")
    assert [d for d in g.errors if "cover" in d.message] == []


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

    It replaced a list written out by hand next to the match, which was a second
    copy of the vocabulary with nothing keeping it honest: a keyword added to the
    match but not to the list would make the compiler tell an author that a
    condition it does support is unknown. Asserting against a literal list here
    would just move that copy into the tests, so this asserts the *property*
    instead — every condition the matcher answers is in the list.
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


def test_every_condition_the_shipped_system_uses_is_recognised(program):
    """The other direction: nothing in `systems/` relies on a condition that has
    quietly stopped being matched.

    Read off the parsed guards rather than grepping the sources — a prose line can
    wrap onto one that begins "on whether this hand is a maximum", and the parser
    is the only thing that knows which `on` is a declaration.
    """
    from bidc.situation import parse_guard, vocabulary

    vocab = set(vocabulary())
    used = {
        words[0]
        for rs in program.situations
        for clause in parse_guard(rs.guard, rs.loc).clauses
        if (words := clause.split())
    }
    assert used, "no situations in the shipped system"
    assert used <= vocab, f"conditions used but not matched: {sorted(used - vocab)}"


#: A minimal argument for each condition that takes one, so the recognition test
#: above can form a well-shaped clause. Conditions taking no argument are absent.
_ARGS = {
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
