"""`bidc export`: one system into a consumer's directory, or every system with
`--all`."""

from __future__ import annotations

import json
from pathlib import Path

from bidc.cli import main

TINY = """\
system {id}
  name Tiny
  summary A test fixture.

open
  cover
  1S    hcp 12+, S 5+
  pass  priority -1   else
"""


def systems(tmp_path: Path, *ids: str) -> Path:
    """A `systems/` directory holding a one-opening system once per id."""
    root = tmp_path / "systems"
    for id_ in ids:
        (root / id_).mkdir(parents=True)
        (root / id_ / "tiny.bid").write_text(TINY.format(id=id_))
    return root


def export(src: Path, *args: str) -> int:
    return main(["--src", str(src), "--no-colour", "--jobs", "1", "export", "--no-db", *args])


def test_all_exports_every_system_and_lists_them(tmp_path):
    out = tmp_path / "out"
    assert export(systems(tmp_path, "mini", "other"), "--all", "--to", str(out), "--create") == 0
    assert (out / "mini" / "bids.json").is_file()
    assert (out / "other" / "graph.json").is_file()
    index = json.loads((out / "systems.json").read_text())
    assert [s["id"] for s in index] == ["mini", "other"]
    assert index[0] == {"id": "mini", "name": "Tiny", "summary": "A test fixture."}


def test_all_asks_before_overwriting(tmp_path):
    src, out = systems(tmp_path, "mini"), tmp_path / "out"
    assert export(src, "--all", "--to", str(out), "--create") == 0
    assert export(src, "--all", "--to", str(out)) == 1
    assert export(src, "--all", "--to", str(out), "--yes") == 0


def test_all_lists_no_system_unless_every_one_exported(tmp_path):
    src, out = systems(tmp_path, "mini", "broken"), tmp_path / "out"
    (src / "broken" / "tiny.bid").write_text("system broken\nopen\n  cover\n  1S  hcp 12+\n")
    assert export(src, "--all", "--to", str(out), "--create") != 0
    assert (out / "mini" / "bids.json").is_file()
    assert not (out / "broken").exists()
    assert not (out / "systems.json").exists()


def test_one_system_writes_into_the_directory_itself(tmp_path):
    out = tmp_path / "out"
    assert export(systems(tmp_path, "mini"), "--to", str(out), "--create") == 0
    assert (out / "bids.json").is_file()
    assert not (out / "systems.json").exists()
