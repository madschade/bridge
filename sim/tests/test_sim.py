"""The simulator, on a one-opening system and the random play strategy."""

from __future__ import annotations

import pytest

from bidc.cli import main as bidc
from bridgesim import (
    Library,
    Lineup,
    Team,
    bid_hand,
    compare,
    contract_of,
    play_hand,
    run_batch,
    run_hand,
)
from bridgesim.scoring import dealer, imps, score, vulnerability, vulnerable
from playc.cards import DECK
from playc.cli import main as playc
from playc.engine import Contract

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
NORTH = ("SA", "SK", "SQ", "S3", "S2", "HA", "HK", "H2", "D4", "D3", "D2", "C3", "C2")
REST = [c for c in DECK if c not in NORTH]
DEAL = {"N": NORTH, "E": tuple(REST[0::3]), "S": tuple(REST[1::3]), "W": tuple(REST[2::3])}

TEAM = Team("tiny", "random")
LINEUP = Lineup(TEAM, TEAM)


@pytest.fixture(scope="module")
def library(tmp_path_factory) -> Library:
    root = tmp_path_factory.mktemp("sim")
    (root / "src" / "tiny").mkdir(parents=True)
    (root / "src" / "tiny" / "tiny.bid").write_text(TINY)
    out = root / "out"
    flags = ["--src", str(root / "src"), "--no-colour", "--jobs", "1"]
    assert bidc([*flags, "export", "--all", "--to", str(out / "systems"), "--create"]) == 0
    assert playc(["build", "random", "--out", str(out / "strategies")]) == 0
    lib = Library(out)
    yield lib
    lib.close()


# --- scoring ---------------------------------------------------------------


@pytest.mark.parametrize(
    ("contract", "vul", "tricks", "expected"),
    [
        ("3N", False, 9, 400),
        ("4S", True, 10, 620),
        ("1N", False, 8, 120),
        ("2HX", False, 8, 470),
        ("1NXX", False, 7, 560),
        ("6S", False, 12, 980),
        ("7N", True, 13, 2220),
        ("4S", True, 9, -100),
        ("4SX", True, 7, -800),
        ("4SX", False, 6, -800),
        ("4SXX", False, 8, -600),
        ("3NX", True, 11, 1150),
    ],
)
def test_score(contract, vul, tricks, expected):
    c = Contract.parse(contract, "N")
    assert score(c.level, c.denom, c.doubled, vul, tricks) == expected


def test_imps():
    assert [imps(d) for d in (0, 10, 20, 450, -50, 5000)] == [0, 0, 1, 10, -2, 24]


def test_board_rotation():
    assert [dealer(b) for b in (1, 2, 5)] == ["N", "E", "N"]
    assert [vulnerability(b) for b in (1, 2, 3, 4, 17)] == ["-", "NS", "EW", "all", "-"]
    assert vulnerable(2, "S") and not vulnerable(2, "E")


# --- the auction -----------------------------------------------------------


def test_contract_of():
    calls = list(zip("NESW" * 2, ["1H", "P", "2H", "P", "P", "P"], strict=False))
    assert contract_of(calls) == Contract(2, "H", "N")
    # South named hearts first, so South declares North's 2H.
    calls = list(zip("NESWNESWN", ["1C", "P", "1H", "P", "2H", "X", "P", "P", "P"], strict=True))
    assert contract_of(calls) == Contract(2, "H", "S", 1)
    assert contract_of(list(zip("NESW", ["P"] * 4, strict=True))) is None


def test_bid_hand(library):
    b = bid_hand(DEAL, LINEUP, "N", library)
    assert b.auction == ["1S", "P", "P", "P"]
    assert b.contract == Contract(1, "S", "N")
    # The fixture says nothing after 1S, so the other three pass for want of a rule.
    assert b.unfound == 3


def test_leading_passes_open_from_the_root(library):
    assert bid_hand(DEAL, LINEUP, "W", library).auction == ["P", "1S", "P", "P", "P"]


# --- play and whole hands --------------------------------------------------


def test_play_hand(library):
    p = play_hand(DEAL, Contract(1, "S", "N"), LINEUP, 7, library)
    assert len(p.cards) == 52 and 0 <= p.tricks <= 13
    assert p == play_hand(DEAL, Contract(1, "S", "N"), LINEUP, 7, library)


def test_run_hand_scores_from_north_south(library):
    r = run_hand(DEAL, LINEUP, 1, 7, library)
    assert r.play is not None
    expected = score(1, "S", 0, False, r.play.tricks)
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
    assert a.boards == b.boards == 6
    assert a.imps == -b.imps and a.won == b.lost and a.tied == b.tied
    assert a.declared + b.declared + report.passed_out == 12
    assert a.calls + b.calls == sum(
        len(h.bidding.calls) for m in report.matches for h in (m.first, m.second)
    )
