"""The auction state: obligations, fits, and what a position's key tells apart."""

from __future__ import annotations

from bidc.core.hands.constraints.constraint import Constraint
from bidc.core.lang.forces import Force
from bidc.core.state import State, initial
from bridgetypes.auction import parse_path
from bridgetypes.calls import PASS, parse_call


def test_an_obligation_belongs_to_a_side_not_to_the_next_seat():
    """A forcing bid binds the bidder's *partner*, and an opponent sits between
    them.

    So the obligation has to survive that opponent's pass — otherwise `1C P 1S P`
    leaves opener looking at a forcing response with no obligation to answer it.
    A bid or double by the opponents is different: it changes the situation and
    releases us.
    """

    # Our side forces; LHO passes. Partner is still obliged.
    st = State(auction=parse_path("1C/P/1S"))
    after_force = st.after(parse_path("P").calls[0], Constraint.any(), force=Force.FORCING)
    assert after_force.forces[1] is Force.FORCING
    after_pass = after_force.after(parse_path("P").calls[0], Constraint.any())
    assert after_pass.force is Force.FORCING, "a pass must not dissolve it"

    # Same position, but the opponent bids instead. The obligation is released.
    after_bid = after_force.after(parse_path("2C").calls[0], Constraint.any())
    assert after_bid.force is Force.NONE


def test_a_fit_belongs_to_the_side_that_agreed_it():
    """N-S agreeing spades says nothing about E-W: `fit` is read per side, like
    forcing obligations and shown suits."""

    st = initial().after(parse_call("1S"), Constraint.any())
    st = st.after(PASS, Constraint.any())
    st = st.after(parse_call("2S"), Constraint.any(), agreed_trump="S")
    assert not st.has_fit  # West, a defender, is to call
    st = st.after(PASS, Constraint.any())
    assert st.has_fit and st.agreed_trump == "S"  # North, the opener


def test_positions_a_guard_can_tell_apart_never_share_a_subtree():
    """The sharing key must hold every fact a situation guard reads. With every
    promise left open, the overcaller's seat after `2S` and after `2C P 2S` used
    to get the same key — so the subtree compiled for "their suit is clubs" was
    reused under a 2S opening, takeout double of clubs and all."""

    weak_two = initial().after(parse_call("2S"), Constraint.any(), shows_suit="S")
    strong = initial().after(parse_call("2C"), Constraint.any())
    strong = strong.after(PASS, Constraint.any())
    strong = strong.after(parse_call("2S"), Constraint.any(), shows_suit="S")
    assert weak_two.role == strong.role
    assert weak_two.key() != strong.key()


def test_a_game_force_lasts_until_game():
    """A later call's weaker obligation does not release a game force, nor does
    their bid; reaching game does."""

    any_ = Constraint.any()
    st = initial().after(parse_call("1C"), any_)
    st = st.after(PASS, any_)
    st = st.after(parse_call("2D"), any_, force=Force.GAME_FORCING)  # responder
    st = st.after(parse_call("2S"), any_)  # their overcall
    assert st.forces[st.seat % 2] is Force.GAME_FORCING
    st = st.after(parse_call("3D"), any_)  # opener's raise, no force of its own
    assert st.forces[0] is Force.GAME_FORCING
    st = st.after(PASS, any_)
    st = st.after(parse_call("5D"), any_)  # game
    assert st.forces[0] is Force.NONE


def test_a_bid_at_game_carries_no_force_or_invitation_below_it():
    """A one-round force or an invitation on a call that is already game invites
    nothing; a slam try above game keeps its invitation, and an ask its force."""

    any_ = Constraint.any()
    st = initial().after(parse_call("1H"), any_).after(PASS, any_)
    assert st.after(parse_call("4D"), any_, force=Force.FORCING).forces[0] is Force.FORCING
    assert st.after(parse_call("5D"), any_, force=Force.FORCING).forces[0] is Force.NONE
    assert st.after(parse_call("4H"), any_, force=Force.INVITATIONAL).forces[0] is Force.NONE
    assert (
        st.after(parse_call("5H"), any_, force=Force.INVITATIONAL).forces[0] is Force.INVITATIONAL
    )
    asked = st.after(parse_call("5N"), any_, force=Force.FORCING, asking="gsf")
    assert asked.forces[0] is Force.FORCING and asked.askings[0] == "gsf"
