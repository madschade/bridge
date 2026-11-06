"""`Bidder`: a dealt hand bid from an exported system."""

from __future__ import annotations

from collections.abc import Iterator
from pathlib import Path

import pytest

from bidc.bidding.choose import Hand, position
from bidc.bidding.db import Bidder
from bidc.cli.main import main
from bidc.core.hands.constraints.constraint import Constraint
from bidc.core.hands.honours import Ak, SideAk, Top
from bridgetypes.calls import PASS, Call, parse_call
from bridgetypes.cards import Card
from bridgetypes.ranks import Rank
from bridgetypes.suits import Suit


def cards(text: str) -> tuple[Card, ...]:
    return tuple(Card(c) for c in text.split())


def calls(path: str) -> list[Call]:
    return [parse_call(c) for c in path.split("/")] if path else []


TINY = """\
system tiny
  name Tiny
  summary A test fixture.

open
  cover
  1S    hcp 12+, S 5+   priority 1
    why   Five spades and an opening.
  pass  priority -1   else
"""

# S AKQ32  H 432  D 432  C 32: 9 HCP, 5-3-3-2.
WEAK = cards("SA SK SQ S3 S2 H4 H3 H2 D4 D3 D2 C3 C2")
# S AKQ32  H AK2  D 432  C 32: 16 HCP.
STRONG = cards("SA SK SQ S3 S2 HA HK H2 D4 D3 D2 C3 C2")


@pytest.fixture(scope="module")
def bidder(tmp_path_factory) -> Iterator[Bidder]:
    root = tmp_path_factory.mktemp("bidder")
    (root / "systems" / "tiny").mkdir(parents=True)
    (root / "systems" / "tiny" / "tiny.bid").write_text(TINY)
    out = root / "out"
    args = ["--src", str(root / "systems"), "--no-colour", "--jobs", "1"]
    assert main([*args, "export", "--all", "--to", str(out), "--create"]) == 0
    with Bidder(out / "tiny") as b:
        yield b


def test_the_highest_priority_match_is_chosen(bidder):
    c = bidder.choose(STRONG, [])
    assert (c.call, c.found, c.path) == (parse_call("1S"), True, "")
    assert c.why == "Five spades and an opening."
    assert bidder.choose(WEAK, []).call == PASS


def test_leading_passes_are_the_opening_position(bidder):
    assert position(calls("P/P")) == ""
    assert position(calls("P/1S/P")) == "1S/P"
    assert bidder.choose(STRONG, calls("P/P/P")).call == parse_call("1S")


def test_a_position_the_system_does_not_reach_passes(bidder):
    c = bidder.choose(STRONG, calls("1H"))
    assert (c.call, c.found, c.path) == (PASS, False, "1H")


def test_a_finished_auction_takes_no_call(bidder):
    with pytest.raises(ValueError):
        bidder.choose(STRONG, calls("P/P/P/P"))


def test_the_id_and_name_come_from_the_export(bidder):
    assert (bidder.id, bidder.name) == ("tiny", "Tiny")


def test_a_missing_export_is_reported(tmp_path: Path):
    with pytest.raises(FileNotFoundError):
        Bidder(tmp_path)


def test_hand_facts():
    h = Hand.of(STRONG)
    assert h.klass.hcp == 16 and h.shape == (2, 3, 3, 5)
    assert (Top("S").count(h.placement), Ak("S").count(h.placement)) == (3, 2)
    assert SideAk("S").count(h.placement) == 2
    assert h.holding(Suit.SPADES) == (Rank.ACE, Rank.KING, Rank.QUEEN, Rank.THREE, Rank.TWO)
    with pytest.raises(ValueError):
        Hand.of(STRONG[:12])
    with pytest.raises(ValueError):
        Hand.of((*STRONG[:12], STRONG[0]))


@pytest.mark.parametrize(
    ("when", "expected"),
    [
        ({}, True),
        ({"hcp": {"min": 17}}, False),
        ({"length": {"S": {"min": 5}, "H": {"max": 3}}}, True),
        ({"totalPoints": {"min": 17, "max": 17}}, True),
        ({"supportPoints": {"trump": "S", "min": 17}}, True),
        ({"ruleOf20": {"min": 24}}, True),
        ({"shortness": {"min": 3}}, False),
        ({"doubletons": {"max": 1}}, True),
        ({"aces": {"min": 2}, "kings": {"min": 2}}, True),
        ({"top": {"H": {"min": 2}}}, True),
        ({"ak": {"D": {"min": 1}}}, False),
        ({"sideAk": {"trump": "H", "min": 3}}, False),
        ({"longer": [{"longer": "H", "shorter": "D"}]}, False),
        ({"longer": [{"longer": "H", "shorter": "D", "orEqual": True}]}, True),
        ({"anyOf": [{"hcp": {"max": 10}}, {"length": {"S": {"min": 5}}}]}, True),
        ({"allOf": [{"anyOf": [{"hcp": {"max": 10}}]}, {"anyOf": [{}]}]}, False),
        ({"notes": ["text only"]}, True),
    ],
)
def test_when_keys(when, expected):
    assert Hand.of(STRONG).meets(Constraint.from_json(when)) is expected


def test_an_unknown_when_key_is_refused():
    with pytest.raises(ValueError, match="unknown `when` key"):
        Constraint.from_json({"hcpp": {"min": 1}})  # type: ignore[typeddict-unknown-key]
