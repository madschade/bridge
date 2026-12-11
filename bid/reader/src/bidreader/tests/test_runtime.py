"""The TypeScript bidding runtime against this reader, on the conformance cases
`bidreader.runtime` writes, with every `when` the `mini` system exports."""

from __future__ import annotations

import json
import shutil
import subprocess
from pathlib import Path

import pytest

from bidreader import runtime
from bridgetypes.contract import Contract, result
from bridgetypes.when import When

from .conftest import MINI, export


@pytest.fixture(scope="module")
def mini_whens(tmp_path_factory) -> list[When]:
    """Every `when` the `mini` system exports, but the catch-alls' `{}`."""
    out = tmp_path_factory.mktemp("mini")
    export(MINI.parent, out, "--system", "mini", errors_expected=True)
    graph = json.loads((out / "graph.json").read_text())
    return [w for n in graph["nodes"].values() if (w := n.get("when"))]


def test_python_meets_its_own_cases():
    assert runtime.verify(runtime.cases(seed=3)) == []


def test_facts_of_a_known_hand():
    f = runtime.facts("SA SK S7 S6 S5 HQ HJ H4 DT D9 D3 C8 C2".split())
    assert (f["hcp"], f["lengthPoints"], f["totalPoints"], f["ruleOf20"]) == (10, 1, 11, 18)
    # The club doubleton counts with three or more trumps; clubs as trumps, two
    # of them, count nothing.
    assert f["shortSuitPoints"] == {"C": 0, "D": 1, "H": 1, "S": 1}
    assert (f["top"]["S"], f["ak"]["S"], f["sideAk"]["H"]) == (2, 2, 2)


def test_result_text():
    three_nt = Contract.parse("3N", "S")
    assert [result(three_nt, t) for t in (9, 10, 7)] == ["made", "made, +1", "down 2"]


@pytest.mark.skipif(shutil.which("node") is None, reason="node is not on PATH")
def test_typescript_meets_the_cases(mini_whens: list[When], tmp_path: Path):
    runtime.write(tmp_path, seed=1, extra=mini_whens)
    data = json.loads((tmp_path / runtime.CASES).read_text())
    assert runtime.verify(data) == []
    done = subprocess.run(
        ["node", str(runtime.CONFORM), str(tmp_path)], capture_output=True, text=True, check=False
    )
    assert done.returncode == 0, done.stdout + done.stderr
