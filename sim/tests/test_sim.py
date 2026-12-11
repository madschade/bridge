"""The simulator, on a one-opening system and the random play strategy."""

from __future__ import annotations

import os
import subprocess
from collections.abc import Iterator
from pathlib import Path

import pytest

from bridgesim.core.dd import declarer_tricks
from bridgesim.core.hand import bid_hand, deals, play_hand, run_batch, run_hand
from bridgesim.core.library import Library, Lineup, Team
from bridgesim.core.match import compare, run_matches
from bridgetypes.cards import DECK, Card
from bridgetypes.contract import Contract
from bridgetypes.deal import board_deal
from bridgetypes.doubled import Doubled
from bridgetypes.ranks import Rank
from bridgetypes.seats import Seat
from bridgetypes.suits import Strain, Suit
from playc.cli.main import main as playc
from score.duplicate import score

TINY = """\
system tiny
  name Tiny
  summary A test fixture.

open
  cover
  1S    hcp 12+, S 5+   priority 1
  pass  priority -1   else
"""

# North: S AKQ32  H AK2  D 432  C 32, a 1S opening.
NORTH = tuple(
    map(Card, ("SA", "SK", "SQ", "S3", "S2", "HA", "HK", "H2", "D4", "D3", "D2", "C3", "C2"))
)
REST = [c for c in DECK if c not in NORTH]
DEAL = {
    Seat.NORTH: NORTH,
    Seat.EAST: tuple(REST[0::3]),
    Seat.SOUTH: tuple(REST[1::3]),
    Seat.WEST: tuple(REST[2::3]),
}


def export_systems(src: Path, out: Path) -> None:
    """Every system under `src` exported into `out` by the compiler, run as a
    program: `bidc`, or the one `BIDC` names."""
    bidc = os.environ.get("BIDC", "bidc")
    cmd = [
        bidc,
        "--src",
        str(src),
        "--no-colour",
        "--jobs",
        "1",
        "export",
        "--all",
        "--to",
        str(out),
        "--create",
    ]
    done = subprocess.run(cmd, capture_output=True, text=True)
    if done.returncode != 0:
        raise RuntimeError(f"{' '.join(cmd)}\n{done.stdout}{done.stderr}")


TEAM = Team("tiny", "random")
LINEUP = Lineup(TEAM, TEAM)


@pytest.fixture(scope="module")
def library(tmp_path_factory) -> Iterator[Library]:
    root = tmp_path_factory.mktemp("sim")
    (root / "src" / "tiny").mkdir(parents=True)
    (root / "src" / "tiny" / "tiny.bid").write_text(TINY)
    out = root / "out"
    export_systems(root / "src", out / "systems")
    assert playc(["build", "random", "--out", str(out / "strategies")]) == 0
    lib = Library(out)
    yield lib
    lib.close()


# --- the auction -----------------------------------------------------------


def test_bid_hand(library):
    b = bid_hand(DEAL, LINEUP, Seat.NORTH, library)
    assert b.auction.path == "1S/P/P/P"
    assert b.contract == Contract(1, Strain.SPADES, Seat.NORTH)
    # The fixture says nothing after 1S, so the other three pass for want of a rule.
    assert b.unfound == 3


def test_leading_passes_open_from_the_root(library):
    assert bid_hand(DEAL, LINEUP, Seat.WEST, library).auction.path == "P/1S/P/P/P"


# --- play and whole hands --------------------------------------------------


def test_play_hand(library):
    p = play_hand(DEAL, Contract(1, Strain.SPADES, Seat.NORTH), LINEUP, 7, library)
    assert len(p.cards) == 52 and 0 <= p.tricks <= 13
    assert p == play_hand(DEAL, Contract(1, Strain.SPADES, Seat.NORTH), LINEUP, 7, library)


def test_run_hand_scores_from_north_south(library):
    r = run_hand(DEAL, LINEUP, 1, 7, library)
    assert r.play is not None
    expected = score(1, Strain.SPADES, Doubled.UNDOUBLED, False, r.play.tricks)
    assert r.score == expected
    assert r.to_json()["bidding"]["contract"] == {
        "level": 1,
        "denom": "S",
        "declarer": "N",
        "doubled": 0,
    }


def test_run_batch_yields_every_board_and_repeats_from_its_seed(library):
    first = [r.to_json() for r in run_batch(6, LINEUP, 3, library)]
    assert [r["board"] for r in first] == [1, 2, 3, 4, 5, 6]
    assert first == [r.to_json() for r in run_batch(6, LINEUP, 3, library)]


def test_compare(library):
    report = compare(6, TEAM, TEAM, 3, library)
    a, b = report.a, report.b
    assert report.boards == a.boards == b.boards == 6
    assert a.imps == -b.imps and a.won == b.lost and a.tied == b.tied
    assert a.declared + b.declared + report.passed_out == 12
    hands = [h for m in run_matches(6, TEAM, TEAM, 3, library) for h in (m.first, m.second)]
    assert a.calls + b.calls == sum(len(h.bidding.calls) for h in hands)


def test_any_board_is_dealt_alone():
    assert board_deal(3, 5) == list(deals(3, 3, first=4))[1][1:]
    assert board_deal(3, 5) != board_deal(4, 5)


def test_workers_give_the_same_boards_in_order(library):
    one = [r.to_json() for r in run_batch(10, LINEUP, 3, library)]
    many = [r.to_json() for r in run_batch(10, LINEUP, 3, library, workers=3)]
    assert one == many
    pairs = [m.to_json() for m in run_matches(10, TEAM, TEAM, 3, library, workers=2)]
    assert [p["board"] for p in pairs] == list(range(1, 11))


# --- double dummy ----------------------------------------------------------

# Each player holds one whole suit.
SUITED = {
    seat: tuple(Card.of(s, r) for r in Rank) for seat, s in zip(Seat, reversed(Suit), strict=True)
}


def test_double_dummy_tricks():
    # North holds every trump: whatever East leads, North ruffs it.
    assert declarer_tricks(SUITED, Contract(7, Strain.SPADES, Seat.NORTH)) == 13
    # In notrump East leads hearts and runs all thirteen.
    assert declarer_tricks(SUITED, Contract(1, Strain.NOTRUMP, Seat.NORTH)) == 0


DD = Team("tiny", double_dummy=True)


def test_two_double_dummy_teams_take_the_solvers_tricks(library):
    r = run_hand(DEAL, Lineup(DD, DD), 1, 7, library)
    assert r.play is not None and r.play.cards == ()
    assert r.play.tricks == declarer_tricks(DEAL, Contract(1, Strain.SPADES, Seat.NORTH))
    assert r.score == score(1, Strain.SPADES, Doubled.UNDOUBLED, False, r.play.tricks)


def test_double_dummy_plays_a_strategy_card_by_card(library):
    contract = Contract(1, Strain.SPADES, Seat.NORTH)
    p = play_hand(DEAL, contract, Lineup(DD, TEAM), 7, library)
    assert len(p.cards) == 52
    # Perfect declarer play against any defence makes at least what perfect
    # defence allows.
    assert p.tricks >= declarer_tricks(DEAL, contract)
    # All four double dummy, played out, take exactly the solver's tricks.
    assert play_hand(DEAL, contract, Lineup(DD, DD), 7, library).tricks == (
        declarer_tricks(DEAL, contract)
    )


def test_a_team_plays_one_way(library):
    with pytest.raises(ValueError, match="not both"):
        Team("tiny", "random", double_dummy=True)
    with pytest.raises(ValueError, match="cannot play"):
        run_hand(DEAL, Lineup(Team("tiny"), TEAM), 1, 7, library)


def test_compare_double_dummy(library):
    report = compare(4, DD, DD, 3, library)
    assert report.boards == 4 and report.a.imps == 0
