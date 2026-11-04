"""`bidc export`: one system into a consumer's directory, or every system with
`--all`."""

from __future__ import annotations

import json
from pathlib import Path

from bidc.cli.main import main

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


def test_an_unchanged_system_is_not_exported_again(tmp_path, capsys):
    src, out = systems(tmp_path, "mini"), tmp_path / "out"
    assert export(src, "--to", str(out), "--create") == 0
    first = (out / "bids.json").stat().st_mtime_ns
    capsys.readouterr()
    assert export(src, "--to", str(out), "--yes") == 0
    assert "up to date" in capsys.readouterr().out
    assert (out / "bids.json").stat().st_mtime_ns == first


def test_a_changed_source_or_rebuild_exports_again(tmp_path, capsys):
    src, out = systems(tmp_path, "mini"), tmp_path / "out"
    assert export(src, "--to", str(out), "--create") == 0
    (src / "mini" / "tiny.bid").write_text(TINY.format(id="mini").replace("12+", "13+"))
    capsys.readouterr()
    assert export(src, "--to", str(out), "--yes") == 0
    assert "up to date" not in capsys.readouterr().out
    assert export(src, "--to", str(out), "--yes", "--rebuild") == 0
    assert "up to date" not in capsys.readouterr().out


def test_a_missing_file_is_not_up_to_date(tmp_path, capsys):
    src, out = systems(tmp_path, "mini"), tmp_path / "out"
    assert export(src, "--to", str(out), "--create") == 0
    (out / "bids.json").unlink()
    capsys.readouterr()
    assert export(src, "--to", str(out), "--yes") == 0
    assert "up to date" not in capsys.readouterr().out
    assert (out / "bids.json").is_file()


def test_an_export_forced_through_errors_is_never_current(tmp_path):
    src, out = systems(tmp_path, "mini"), tmp_path / "out"
    (src / "mini" / "tiny.bid").write_text("system mini\nopen\n  cover\n  1S  hcp 12+\n")
    assert export(src, "--to", str(out), "--create", "--force") != 0
    assert (out / "bids.json").is_file()
    assert not (out / ".bidc-fingerprint").exists()


def test_web_writes_only_the_static_site_format(tmp_path):
    out = tmp_path / "out"
    assert export(systems(tmp_path, "mini"), "--all", "--web", "--to", str(out), "--create") == 0
    assert sorted(p.name for p in (out / "mini").iterdir()) == [
        ".bidc-fingerprint",
        "index.json",
        "meanings.json",
        "nodes",
    ]
    index = json.loads((out / "mini" / "index.json").read_text())
    assert index["nodes"] == 2
    assert index["source"].startswith("bidc:")
    assert [s["id"] for s in json.loads((out / "systems.json").read_text())] == ["mini"]


def test_web_is_up_to_date_until_the_format_changes(tmp_path, capsys):
    src, out = systems(tmp_path, "mini"), tmp_path / "out"
    assert export(src, "--web", "--to", str(out), "--create") == 0
    capsys.readouterr()
    assert export(src, "--web", "--to", str(out), "--yes") == 0
    assert "up to date" in capsys.readouterr().out
    assert export(src, "--to", str(out), "--yes") == 0
    assert "up to date" not in capsys.readouterr().out
    assert (out / "bids.json").is_file()
