"""The constraint language: metrics, counts and partnership totals, parsed into
constraints."""

from __future__ import annotations

import pytest

from bidc.core.hands.masks import bounds, full_mask
from bidc.core.hands.models import Bounds, HandClass, Spread
from bidc.core.lang.errors import SourceError
from bidc.core.lang.expr import Env, parse_constraint
from bridgetypes.by_suit import BySuit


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

    nt = bounds(parse_constraint("hcp 15-17, aces 0 | hcp 15-17, aces 4", Env(defs={})).mask())
    env = Env(defs={}, partner=nt)
    four = parse_constraint("team-aces 4", env)
    some = parse_constraint("team-aces <=2", env)

    def fits(c, hc):
        return any(t.holds(hc) for t in c.terms)

    # No ace and 12 HCP of queens and jacks: partner's 15 needs an ace, so has four.
    assert fits(four, HandClass(BySuit(3, 3, 3, 4), 12, 0, 0))
    assert not fits(some, HandClass(BySuit(3, 3, 3, 4), 12, 0, 0))
    # No ace, two kings and a jack: partner may have none — neither rule is sure.
    assert not fits(four, HandClass(BySuit(3, 3, 3, 4), 7, 0, 2))
    # One ace and no king: partner has none, so one in all.
    assert fits(some, HandClass(BySuit(3, 3, 3, 4), 10, 1, 0))
    assert not fits(four, HandClass(BySuit(3, 3, 3, 4), 10, 1, 0))


# --- diagnostics ----------------------------------------------------------


def test_an_unknown_metric_names_the_alternatives():
    with pytest.raises(SourceError) as e:
        parse_constraint("hpc 15+", Env(defs={}))
    assert "hpc" in str(e.value)
    # The hint has to name the real metrics, or the error is a dead end.
    assert "hcp" in e.value.hint


def test_team_sp_reads_partner_in_the_unit_they_limited():
    """A raise promised support points; a rebid promised HCP. `team-sp` reads
    partner in whichever is narrower, and `-mid` is the median of that range."""

    # Promised 10-12 support points in spades, any HCP: read as support points.
    raise_ = Bounds(
        Spread(0, 12, 6),
        BySuit(0, 0, 0, 3),
        BySuit(Spread(0, 30, 9), Spread(0, 30, 9), Spread(0, 30, 9), Spread(10, 12, 11)),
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
        Spread(13, 15, 14),
        BySuit(0, 0, 0, 4),
        BySuit(*[Spread(13, 28, 16)] * 4),
    )
    env = Env(defs={}, trump="S", partner=rebid)
    assert parse_constraint("team-sp 25+", env).to_json() == {
        "supportPoints": {"trump": "S", "min": 12}
    }
    assert parse_constraint("team-sp-max 25+", env).to_json() == {
        "supportPoints": {"trump": "S", "min": 10}
    }


def test_suit_comparison_is_not_a_length_bound():
    """`H>S` compares two suits; `H>=5` bounds one. Same operator, and getting
    the disambiguation wrong silently changes the rule."""
    cmp_ = parse_constraint("H>S", Env(defs={}))
    assert cmp_.to_json() == {"longer": [{"longer": "H", "shorter": "S"}]}
    bound = parse_constraint("H>=5", Env(defs={}))
    assert bound.to_json() == {"length": {"H": {"min": 5}}}


@pytest.mark.parametrize(
    ("text", "key"),
    [
        ("hcp 12+", "hcp"),
        ("tp 13+", "totalPoints"),
        ("totalpoints 13+", "totalPoints"),
        ("r20 20+", "ruleOf20"),
        ("ruleof20 20+", "ruleOf20"),
        ("short 2+", "shortness"),
        ("shortness 2+", "shortness"),
        ("doubletons <=1", "doubletons"),
        ("aces 2", "aces"),
        ("kings 1+", "kings"),
        ("sp(H) 6-9", "supportPoints"),
        ("supportpoints(H) 6-9", "supportPoints"),
        ("top S 2+", "top"),
        ("ak H 1+", "ak"),
        ("side-ak(S) 0", "sideAk"),
    ],
)
def test_every_metric_word_is_read_as_its_metric(text, key):
    assert key in parse_constraint(text, Env(defs={})).to_json()


def test_the_trump_suit_comes_from_the_rule_set_unless_written():
    assert parse_constraint("sp 6-9", Env(defs={}, trump="S")).to_json() == {
        "supportPoints": {"trump": "S", "min": 6, "max": 9}
    }
    with pytest.raises(SourceError, match="sp needs a trump suit"):
        parse_constraint("sp 6-9", Env(defs={}))


def test_an_unknown_word_lists_every_metric():
    with pytest.raises(SourceError) as e:
        parse_constraint("hcpp 12+", Env(defs={}))
    for word in (
        "hcp",
        "tp",
        "sp",
        "r20",
        "short",
        "doubletons",
        "aces",
        "kings",
        "top",
        "ak",
        "side-ak",
    ):
        assert word in e.value.hint


def test_a_partnership_total_names_what_is_wrong():
    env = Env(defs={}, partner=bounds(full_mask()))
    with pytest.raises(SourceError, match="unknown partnership total"):
        parse_constraint("team-hcp-low 25+", env)
