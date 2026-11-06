"""The TypeScript bidding runtime against Python, on the conformance cases
`bidc runtime` writes, with every `when` the `mini` system exports."""

from __future__ import annotations

import json
import shutil
import subprocess
from pathlib import Path

import pytest

from bidc.bidding.choose import Hand
from bidc.core.graph import Graph
from bidc.core.hands.constraints.constraint import Constraint
from bidc.export import runtime
from bridgetypes.cards import Card
from bridgetypes.contract import Contract, result
from bridgetypes.when import When


def _whens(graph: Graph) -> list[When]:
    return [w for n in graph.nodes.values() if (w := n.when.to_json())]


def test_python_meets_its_own_cases():
    assert runtime.verify(runtime.cases(seed=3)) == []


def test_an_exported_when_admits_the_hands_its_constraint_does(compiled: Graph):
    """The website matches hands against the exported `when`; the compiler
    proved the system over the constraint it came from."""
    data = runtime.cases(seed=2)
    hands = [Hand.of(Card(c) for c in h["cards"]) for h in data["hands"]]
    for node in compiled.nodes.values():
        if node.when.is_any():
            continue  # a catch-all: its hands are a mask, and it exports as `{}`
        exported = Constraint.from_json(node.when.to_json())
        for h in hands:
            assert h.meets(exported) == h.meets(node.when), (node.sample_path, h.cards)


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
def test_typescript_meets_the_cases(compiled: Graph, tmp_path: Path):
    runtime.write(tmp_path, seed=1, extra=_whens(compiled))
    data = json.loads((tmp_path / runtime.CASES).read_text())
    assert runtime.verify(data) == []
    done = subprocess.run(
        ["node", str(runtime.CONFORM), str(tmp_path)], capture_output=True, text=True, check=False
    )
    assert done.returncode == 0, done.stdout + done.stderr
