"""Auctions, seats, configs, bidding at tables, and training, on a one-opening
system and a small corpus."""

from __future__ import annotations

import json
import random

import numpy as np
import pytest
import torch

from bridgetypes.auction import parse_path
from bridgetypes.calls import PASS
from bridgetypes.seats import Seat
from model.core.auction import AuctionState
from model.core.bidding import Models, bid_boards
from model.core.config import RunConfig
from model.core.encode import CALLS
from model.core.measure import system_bid
from model.core.nets import Policy
from model.core.seats import (
    NAMED_SYSTEM,
    OTHER_MODEL,
    OTHER_SYSTEM,
    PASSER,
    SAME,
    Caller,
    Table,
    identities,
)
from model.core.train import train

# --- the auction -----------------------------------------------------------


def test_auction_state_follows_the_laws():
    # Random legal auctions, checked call by call against bidc's laws.
    rng = random.Random(1)
    for _ in range(300):
        state = AuctionState()
        while not state.finished:
            laws = parse_path("/".join(state.calls))
            assert not laws.finished
            legal = [CALLS[i] for i in np.flatnonzero(state.legal())]
            assert legal == [c.segment for c in laws.legal_calls()]
            # Mostly passes, so auctions end as well as climb.
            state.add("P" if rng.random() < 0.6 else rng.choice(legal))
        assert parse_path("/".join(state.calls)).finished


# --- seats and tables ------------------------------------------------------


def test_callers_parse():
    assert Caller.parse("learner:a") == Caller("learner", "a")
    assert Caller.parse("pass") == Caller("pass")
    assert str(Caller.parse("frozen:run/a/latest")) == "frozen:run/a/latest"
    for bad in ("bot:a", "learner", "pass:x"):
        with pytest.raises(ValueError):
            Caller.parse(bad)


def test_tables_swap_and_say_who_sits_where():
    t = Table.parse("learner:a", "system:sayc", "learner:a", "pass")
    assert str(t.swapped()) == "N=system:sayc  E=learner:a  S=pass  W=learner:a"
    # North sees: partner the same model, East a known system, West a passer.
    assert identities(t, Seat.NORTH, ("sayc",)) == (SAME, NAMED_SYSTEM, PASSER)
    assert identities(t, Seat.NORTH, ()) == (SAME, OTHER_SYSTEM, PASSER)
    t = Table.parse("learner:a", "learner:b", "learner:a", "frozen:x/a/latest")
    assert identities(t, Seat.NORTH, ()) == (SAME, OTHER_MODEL, OTHER_MODEL)


# --- configs ---------------------------------------------------------------

TABLE = {"N": "learner:a", "E": "system:tiny", "S": "learner:a", "W": "system:tiny"}


def test_config_reads_tables_and_settings():
    c = RunConfig.parse({"train": {"rounds": 3}, "table": [TABLE, TABLE | {"weight": 2}]}, "run")
    assert c.name == "run" and c.training.rounds == 3 and c.training.deals == 512
    assert c.learners == ("a",) and c.systems == ("tiny",)
    assert [t.weight for t in c.tables] == [1.0, 2.0]


@pytest.mark.parametrize(
    "raw",
    [
        {"table": [{"N": "learner:a", "E": "pass", "S": "learner:a"}]},
        {"table": [TABLE], "train": {"rouns": 3}},
        {"table": [TABLE], "tabel": []},
        {"table": [{"N": "pass", "E": "pass", "S": "pass", "W": "pass"}]},
        {"table": [TABLE], "start": {"b": "run/b/latest"}},
        {"table": [TABLE], "train": {"reward": "imps"}},
        {"table": [TABLE], "train": {"rounds": "3"}},
        {"table": [TABLE], "train": {"rounds": True}},
        {"table": [TABLE | {"weight": "2"}]},
        {"table": [TABLE], "data": {"seed": 1.5}},
        {"table": TABLE},
    ],
)
def test_config_refuses_mistakes(raw):
    with pytest.raises(ValueError):
        RunConfig.parse(raw, "run")


# --- bidding at tables -----------------------------------------------------


def test_a_system_table_bids_as_the_system(setup):
    boards = list(setup.corpus.boards())
    table = Table.parse("system:tiny", "system:tiny", "system:tiny", "system:tiny")
    biddings, kept = bid_boards(boards, [table] * len(boards), Models(setup.library))
    assert [b.auction for b in biddings] == [
        system_bid("tiny", setup.library)(b).auction for b in boards
    ]
    assert kept == {}


def test_learners_make_legal_calls_and_keep_them(setup):
    boards = list(setup.corpus.boards())
    table = Table.parse("learner:a", "pass", "learner:a", "system:tiny")
    models = Models(setup.library, {"a": Policy(("tiny",), hidden=32, embed=8)})
    biddings, kept = bid_boards(
        boards, [table] * len(boards), models, generator=torch.Generator().manual_seed(1)
    )
    learner_calls = 0
    for b in biddings:
        assert b.auction.finished
        assert all(c.call == PASS for c in b.calls if c.seat == "E")
        learner_calls += sum(c.seat in "NS" for c in b.calls)
    calls = kept["a"]
    assert len(calls) == learner_calls
    assert all(np.concatenate(calls.north_south))
    # The policy sees one hand; only the critic sees all four.
    assert np.concatenate([p.hand for p in calls.players]).shape[1] == 52
    assert np.concatenate([c.hands for c in calls.critics]).shape[1] == 4 * 52


# --- training --------------------------------------------------------------


def test_training_runs_saves_and_resumes(setup, tmp_path):
    raw = {
        "name": "tiny-run",
        "data": {"corpus": str(setup.root / "deals.db"), "train": [1, 16], "holdout": [17, 24]},
        "train": {
            "rounds": 2,
            "deals": 8,
            "save_every": 1,
            "eval_every": 2,
            "eval_deals": 8,
            "hidden": 32,
        },
        "table": [
            TABLE,
            {"N": "learner:a", "E": "frozen:tiny-run/a/round-0001", "S": "learner:a", "W": "pass"},
        ],
    }
    raw["train"]["reward"] = "best"
    said = []
    run = train(RunConfig.parse(raw, "x"), "", setup.library, say=said.append, runs=tmp_path)
    assert sorted(p.name for p in (run / "a").iterdir()) == [
        "latest.pt",
        "round-0001.pt",
        "round-0002.pt",
        "training.pt",
    ]
    log = [json.loads(line) for line in (run / "log.jsonl").read_text().splitlines()]
    assert [e["round"] for e in log] == [1, 2]
    assert log[0]["held_out"] is None and len(log[1]["held_out"]) == 2
    # The frozen copy saved at round 1 is a seat from round 2 on.
    assert any("frozen:tiny-run/a/round-0001" in s for s in said)

    with pytest.raises(FileExistsError):
        train(RunConfig.parse(raw, "x"), "", setup.library, say=said.append, runs=tmp_path)
    raw["train"]["rounds"] = 3
    train(RunConfig.parse(raw, "x"), "", setup.library, resume=True, say=said.append, runs=tmp_path)
    log = [json.loads(line) for line in (run / "log.jsonl").read_text().splitlines()]
    assert [e["round"] for e in log] == [1, 2, 3]
    assert Policy.load(run / "a" / "latest.pt").systems == ("tiny",)

    # A second run starts from the first one's weights.
    raw2 = raw | {"name": "next", "start": {"a": "tiny-run/a/latest"}, "table": [TABLE]}
    raw2["train"] = raw["train"] | {"rounds": 1, "eval_every": 5}
    said.clear()
    train(RunConfig.parse(raw2, "x"), "", setup.library, say=said.append, runs=tmp_path)
    assert "learner a starts from tiny-run/a/latest" in said


def test_an_untrained_policy_bids_cheaply(setup):
    board = next(setup.corpus.boards())
    table = Table.parse("learner:a", "learner:a", "learner:a", "learner:a")
    policy = Policy()
    _, kept = bid_boards([board], [table], Models(setup.library, {"a": policy}), greedy=True)
    x = kept["a"].players[0]
    p = dict(zip(CALLS, torch.softmax(policy(x), dim=-1)[0].tolist(), strict=True))
    # The dealer's first call: pass likeliest, every one-level bid alike,
    # each two-level bid six times less likely.
    assert p["P"] > p["1C"] * 5
    assert p["1C"] == pytest.approx(p["1N"]) == pytest.approx(p["2C"] * 6)
