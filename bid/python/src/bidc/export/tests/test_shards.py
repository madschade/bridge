"""The sharded format: meanings stored once, the tree in shards."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from bidc.core.graph import OutNode
from bidc.core.hands.constraints.constraint import Constraint
from bidc.export.rows import FlatRow
from bidc.export.shards import write_shards
from bridgetypes.artifacts import Meaning
from bridgetypes.calls import call_from_json, parse_call


def row(path: str, display: str) -> FlatRow:
    call = parse_call(path.rsplit("/", 1)[-1])
    return FlatRow(path, OutNode(id=path, call=call, when=Constraint.any(), display=display))


def segment(m: Meaning) -> str:
    return call_from_json(m["call"]).segment


ROWS = [
    row("1C", "clubs"),
    row("1C/P", "pass"),
    row("1C/P/1H", "hearts"),
    row("1C/X", "takeout"),
    row("1H", "hearts"),
    row("1H/P", "pass"),
]


def read(dest: Path) -> tuple[dict, list[Meaning], list[list[int]]]:
    index = json.loads((dest / "index.json").read_text())
    meanings = json.loads((dest / "meanings.json").read_text())
    entries = []
    for k in range(-(-index["nodes"] // index["shardSize"])):
        entries += json.loads((dest / "nodes" / f"{k}.json").read_text())
    return index, meanings, entries


@pytest.mark.parametrize("shard_size", [1, 2, 1024])
def test_the_tree_reads_back_whatever_the_shard_size(tmp_path, shard_size):
    write_shards(ROWS, tmp_path, "test", shard_size)
    index, meanings, entries = read(tmp_path)

    def walk(node: int, prefix: str) -> list[tuple[str, str]]:
        meaning, *kids = entries[node]
        seg = segment(meanings[meaning])
        path = f"{prefix}/{seg}" if prefix else seg
        out = [(path, meanings[meaning]["display"])]
        for kid in kids:
            out += walk(kid, path)
        return out

    rebuilt = [pair for root in index["roots"] for pair in walk(root, "")]
    assert rebuilt == [(r.path, r.node.display) for r in ROWS]
    assert len(list((tmp_path / "nodes").iterdir())) == -(-len(ROWS) // shard_size)


def test_equal_meanings_are_stored_once(tmp_path):
    stats = write_shards(ROWS, tmp_path, "test")
    _, meanings, _ = read(tmp_path)
    assert stats.meanings == len(meanings) == 4  # each pass, and each 1H, is one meaning
    assert all("path" not in m for m in meanings)


def test_the_index_describes_the_tree(tmp_path):
    write_shards(ROWS, tmp_path, "bidc:abc")
    index, _, _ = read(tmp_path)
    assert index["roots"] == [0, 4]
    assert index["nodes"] == 6
    assert index["source"] == "bidc:abc"
    assert index["stats"] == {"nodes": 6, "leaves": 3, "maxDepth": 3}


def test_the_version_follows_the_content(tmp_path):
    a = write_shards(ROWS, tmp_path / "a", "one").version
    b = write_shards(ROWS, tmp_path / "b", "two").version
    c = write_shards([*ROWS[:-1], row("1H/P", "other")], tmp_path / "c", "one").version
    assert a == b != c


def test_a_rewrite_leaves_no_stale_shards(tmp_path):
    write_shards(ROWS, tmp_path, "test", shard_size=1)
    write_shards(ROWS[:2], tmp_path, "test", shard_size=1)
    assert sorted(p.name for p in (tmp_path / "nodes").iterdir()) == ["0.json", "1.json"]
    assert sorted(p.name for p in tmp_path.iterdir()) == ["index.json", "meanings.json", "nodes"]


def test_a_row_before_its_parent_is_refused(tmp_path):
    with pytest.raises(ValueError, match="does not precede"):
        write_shards([row("1C/P", "pass")], tmp_path, "test")
