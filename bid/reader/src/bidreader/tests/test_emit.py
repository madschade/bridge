"""The modules `bidc emit` writes: each language's index names the system, and
the Python and TypeScript systems give the same calls and `has_calls`."""

from __future__ import annotations

import json
import shutil
import subprocess
from pathlib import Path

import pytest

from bidreader.bidder import System, load_emitted
from bridgetypes.calls import PASS, Call, parse_call

from .conftest import emit

#: Auctions to ask both languages about: the opening position, and after
#: openings, responses and an all-pass start.
AUCTIONS = ["", "P", "P/P/P/P", "1C", "1C/P", "1H/P/2H"]


@pytest.fixture(scope="module")
def emitted(tmp_path_factory) -> tuple[Path, Path]:
    """`mini` emitted: its Python and TypeScript folders."""
    return emit(tmp_path_factory.mktemp("emit"))


def calls_of(auction: str) -> list[Call]:
    return [parse_call(s) for s in auction.split("/") if s]


def test_the_python_index_names_and_loads_the_system(emitted):
    py, _ = emitted
    systems = load_emitted(py)
    assert list(systems) == ["mini"]
    entry = systems["mini"]
    assert entry.title != ""
    mini = entry.load()
    assert isinstance(mini, System)
    assert type(mini).id == "mini"
    assert mini.calls([]) != []
    for a in AUCTIONS:
        assert mini.has_calls(calls_of(a)) == bool(mini.calls(calls_of(a))), a
    assert mini.calls([PASS] * 4) == []


@pytest.mark.skipif(shutil.which("node") is None, reason="node is not on PATH")
def test_the_typescript_system_answers_as_the_python_one(emitted):
    py, ts = emitted
    script = f"""
import {{ systems }} from {json.dumps(str(ts / "index.ts"))}
import {{ optionJson }} from {json.dumps(str(ts / "bidder.ts"))}
import {{ parseCall }} from {json.dumps(str(ts / "runtime.ts"))}
const [entry] = systems
const mini = await entry.load()
const out = {{ id: entry.id, title: entry.title, calls: {{}}, has: {{}} }}
for (const a of {json.dumps(AUCTIONS)}) {{
  const auction = a.split('/').filter((s) => s !== '').map(parseCall)
  out.calls[a] = mini.calls(auction).map(optionJson)
  out.has[a] = mini.hasCalls(auction)
}}
console.log(JSON.stringify(out))
"""
    done = subprocess.run(
        ["node", "--input-type=module", "-e", script], capture_output=True, text=True, check=True
    )
    got = json.loads(done.stdout)
    entry = load_emitted(py)["mini"]
    mini = entry.load()
    assert got["id"] == "mini"
    assert got["title"] == entry.title
    for a in AUCTIONS:
        want = [c.to_json() for c in mini.calls(calls_of(a))]
        assert got["calls"][a] == want, a
        assert got["has"][a] == bool(want), a
