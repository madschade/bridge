"""Matching `on` guards against a state, with the conditions read off the
matcher itself."""

from __future__ import annotations

import pytest

from bidc.core.hands.constraints.constraint import Constraint
from bidc.core.lang.expr import Env, parse_constraint
from bidc.core.lang.lines import SourceError
from bidc.core.lang.roles import ROLES
from bidc.core.lang.situation import parse_guard
from bidc.core.matcher import Matcher, vocabulary
from bidc.core.state import initial
from bridgetypes.auction import parse_path
from bridgetypes.calls import DOUBLE, PASS, parse_call

# --- the condition vocabulary is derived, not written out ------------------


def test_the_condition_vocabulary_is_read_off_the_matcher():
    """`vocabulary()` must come from `_clause`'s own patterns.

    A list written out by hand next to the match would be a second copy of the
    vocabulary with nothing keeping it honest. Asserting against a literal list
    here would just move that copy into the tests, so this asserts the
    *property* instead — every condition the matcher answers is in the list.
    """

    vocab = vocabulary()
    assert set(ROLES) <= set(vocab)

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

    st = _state_with_a_call()
    held = Matcher(st).match(parse_guard("uncontested")) is not None
    assert (Matcher(st).match(parse_guard("not uncontested")) is not None) is not held
    with pytest.raises(SourceError, match="cannot bind"):
        Matcher(st).match(parse_guard("not we-opened suit as X"))


def test_an_unknown_condition_is_offered_the_derived_list():
    """The diagnostic on a misspelling has to name real conditions, which is the
    whole reason the list exists."""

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
    "contract": "as T",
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

    st = initial()
    return st.after(parse_call("1H"), Constraint.any(), shows_suit="H")


def test_partner_range_and_undoubled_read_the_state():

    narrow = initial().after(parse_call("1N"), parse_constraint("hcp 15-17", Env(defs={})))
    narrow = narrow.after(PASS, Constraint.any())
    assert Matcher(narrow).match(parse_guard("partner-range <=7")) is not None
    assert Matcher(narrow).match(parse_guard("undoubled")) is not None
    wide = initial().after(parse_call("1S"), parse_constraint("hcp 11-21", Env(defs={})))
    wide = wide.after(PASS, Constraint.any())
    assert Matcher(wide).match(parse_guard("partner-range <=7")) is None
    doubled = initial().after(parse_call("1N"), Constraint.any()).after(DOUBLE, Constraint.any())
    assert Matcher(doubled).match(parse_guard("undoubled")) is None


def test_competition_facts_track_who_acted_since_the_opponents_came_in():
    """`competed` counts a seat's bids and doubles since the other side first
    came in; `partner-acted-since-me` says whether partner has acted since this
    seat last did. Rule sets build "decide once, again only with new
    information" out of the two."""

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
