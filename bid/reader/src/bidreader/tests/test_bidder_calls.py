"""A compiled system's `calls`, in Python and TypeScript, gives at each
position the calls `bidc build`'s tree has there, each meaning what its node says."""

from __future__ import annotations

import json
import shutil
import subprocess
from pathlib import Path

import pytest

from bidreader.bid import segments_of
from bridgetypes.calls import parse_call

from .conftest import build, emit, mini

TS = Path(__file__).resolve().parents[1] / "ts" / "calls.ts"


@pytest.fixture(scope="module")
def tree(tmp_path_factory) -> tuple[tuple[Path, Path], dict[str, list[str]]]:
    """`mini` compiled (its Python and TypeScript folders), and each
    position's children in its tree (`bids.json`), as JSON, by the auction before them."""
    out = tmp_path_factory.mktemp("calls")
    rows = build(out / "build", "--no-db") / "bids.json"
    folders = emit(out / "emit")
    kids: dict[str, list[str]] = {}
    for row in json.loads(rows.read_text(encoding="utf-8")):
        path = row.pop("path").split("/")
        kids.setdefault("/".join(path[:-1]), []).append(json.dumps(row, ensure_ascii=False))
    return folders, kids


def test_the_python_bidder_gives_each_position_its_tree_calls(tree):
    (py, _), kids = tree
    bidder = mini(py)
    assert len(kids) > 20
    for parent, want in kids.items():
        got = bidder.calls([parse_call(s) for s in segments_of(parent)])
        assert [json.dumps(c.to_json(), ensure_ascii=False) for c in got] == want, parent


@pytest.mark.skipif(shutil.which("node") is None, reason="node is not on PATH")
def test_the_typescript_bidder_gives_each_position_its_tree_calls(tree):
    (_, ts), kids = tree
    parents = list(kids)
    done = subprocess.run(
        ["node", str(TS), str(ts), "mini"],
        input="".join(f"{p or '-'}\n" for p in parents),
        capture_output=True,
        text=True,
        check=True,
    )
    got = done.stdout.splitlines()
    assert len(got) == len(parents)
    for parent, line in zip(parents, got, strict=True):
        assert [json.dumps(c, ensure_ascii=False) for c in json.loads(line)] == kids[parent], parent
