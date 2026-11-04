"""The artifacts each fixture system compiles to, byte for byte, against the
copies kept in `snapshots/<system>/`.

The other artifact tests check what the output means. This one checks what it
is: key order, the order of factored cases, node ids. A change that means to
leave the output alone shows here that it did.

When a change to the output is intended, rewrite the copies and review their
diff with the change:

    BIDC_UPDATE_SNAPSHOTS=1 uv run pytest bid/src/bidc/tests/test_snapshots.py
"""

from __future__ import annotations

import json
import os
from pathlib import Path

import pytest

from bidc.export.write import write_all
from bidc.tests.support import FIXTURES, SNAPSHOTS, build

FILES = ("graph.json", "bids.json")
UPDATE = os.environ.get("BIDC_UPDATE_SNAPSHOTS") == "1"


def _systems() -> list[str]:
    return sorted(p.name for p in FIXTURES.iterdir() if p.is_dir())


@pytest.mark.parametrize("system", _systems())
def test_the_artifacts_match_their_snapshots(system: str, tmp_path: Path):
    program, graph, _ = build(FIXTURES / system)
    write_all(graph, program, tmp_path, db=False)
    kept = SNAPSHOTS / system
    if UPDATE:
        kept.mkdir(parents=True, exist_ok=True)
        for name in FILES:
            (kept / name).write_bytes((tmp_path / name).read_bytes())
    for name in FILES:
        expected = kept / name
        assert expected.is_file(), f"no snapshot {expected}: run with BIDC_UPDATE_SNAPSHOTS=1"
        got = (tmp_path / name).read_text()
        want = expected.read_text()
        assert got == want, f"{system}/{name} differs from its snapshot: {_difference(want, got)}"


def _difference(want: str, got: str) -> str:
    """Where two artifacts first differ, readably: `graph.json` is one line."""
    if want.count("\n") > 1:
        pairs = zip(want.splitlines(), got.splitlines(), strict=False)
        line = next((i for i, (a, b) in enumerate(pairs) if a != b), None)
        if line is not None:
            return (
                f"line {line + 1}:\n  was {want.splitlines()[line]}\n  now {got.splitlines()[line]}"
            )
        return f"{want.count(chr(10))} lines, now {got.count(chr(10))}"
    a, b = json.loads(want), json.loads(got)
    if a == b:
        return "the same JSON, written differently (key order or spacing)"
    na, nb = a.get("nodes", {}), b.get("nodes", {})
    gone, new = sorted(na.keys() - nb.keys()), sorted(nb.keys() - na.keys())
    changed = sorted(k for k in na.keys() & nb.keys() if na[k] != nb[k])
    parts = []
    if gone or new:
        parts.append(f"{len(gone)} node ids gone, {len(new)} new")
    if changed:
        k = changed[0]
        parts.append(f"{len(changed)} nodes changed, first {k}:\n  was {na[k]}\n  now {nb[k]}")
    if a.get("roots") != b.get("roots"):
        parts.append("the roots changed")
    return "; ".join(parts) or "outside the nodes"
