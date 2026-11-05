"""The sharded format: the per-auction rows split into files a browser fetches.

`bids.json` has millions of rows but only a few thousand distinct meanings, so
the meanings are stored once and the structure refers to them by index:

    index.json      roots, node count, shard size, totals, and a version
    meanings.json   the distinct rows without `path`: what each call says
    nodes/<k>.json  the structure, SHARD_SIZE nodes per file. Node
                    k * SHARD_SIZE + i is entry i: [meaning, ...children]

Node numbers are row numbers in walk order (each row before its children), so a
node's children are almost always in its own file, and walking an auction
fetches a handful of small files.

`version` is a hash of the content. A page fetches every file but the index
with `?v=<version>`, so a browser never mixes shards from two exports.
"""

from __future__ import annotations

import hashlib
import json
import shutil
from collections.abc import Iterable
from dataclasses import dataclass
from pathlib import Path

from bridgetypes.artifacts import Meaning, ShardIndex, ShardTotals

from .rows import FlatRow, meaning, parent_of

SHARD_SIZE = 1024

FILES = frozenset({"index.json", "meanings.json", "nodes"})


@dataclass(slots=True)
class ShardStats:
    nodes: int = 0
    meanings: int = 0
    shards: int = 0
    bytes_meanings: int = 0
    bytes_nodes: int = 0
    version: str = ""


def _dumps(value) -> str:
    return json.dumps(value, ensure_ascii=False, separators=(",", ":"))


def write_shards(
    rows: Iterable[FlatRow], dest: Path, source: str, shard_size: int = SHARD_SIZE
) -> ShardStats:
    """Write `rows` (path-keyed, each after its parent) into `dest`.

    `source` names the export the files were made from, for the reader to tell
    two exports apart. The index is written last, so a reader that sees the new
    index finds the files it names.
    """
    meaning_ids: dict[str, int] = {}
    meanings: list[Meaning] = []
    meaning_of: list[int] = []
    children: dict[int, list[int]] = {}
    roots: list[int] = []
    ancestors: list[tuple[str, int]] = []
    max_depth = 0

    for path, n in rows:
        said = meaning(n)
        # A meaning carries its fields in one fixed order (`rows.meaning`), so
        # equal meanings serialise identically.
        key = _dumps(said)
        m = meaning_ids.get(key)
        if m is None:
            m = meaning_ids[key] = len(meanings)
            meanings.append(said)

        node = len(meaning_of)
        meaning_of.append(m)

        parent = parent_of(path)
        while ancestors and ancestors[-1][0] != parent:
            ancestors.pop()
        if not parent:
            roots.append(node)
        elif not ancestors:
            raise ValueError(f"{path}: its parent row does not precede it")
        else:
            children.setdefault(ancestors[-1][1], []).append(node)
        ancestors.append((path, node))
        max_depth = max(max_depth, len(ancestors))

    total = len(meaning_of)
    if total == 0:
        raise ValueError("no rows to write")

    digest = hashlib.sha256()
    meanings_text = _dumps(meanings)
    digest.update(meanings_text.encode())

    shards: list[str] = []
    leaves = 0
    for start in range(0, total, shard_size):
        entries = []
        for node in range(start, min(start + shard_size, total)):
            kids = children.get(node, [])
            leaves += not kids
            entries.append([meaning_of[node], *kids])
        text = _dumps(entries)
        digest.update(text.encode())
        shards.append(text)

    version = digest.hexdigest()[:16]
    index = ShardIndex(
        version=version,
        source=source,
        roots=roots,
        nodes=total,
        shardSize=shard_size,
        stats=ShardTotals(nodes=total, leaves=leaves, maxDepth=max_depth),
    )

    dest.mkdir(parents=True, exist_ok=True)
    nodes_tmp = dest / "nodes.tmp"
    shutil.rmtree(nodes_tmp, ignore_errors=True)
    nodes_tmp.mkdir()
    for k, text in enumerate(shards):
        (nodes_tmp / f"{k}.json").write_text(text, encoding="utf-8")
    old = dest / "nodes.old"
    shutil.rmtree(old, ignore_errors=True)
    if (dest / "nodes").exists():
        (dest / "nodes").rename(old)
    nodes_tmp.rename(dest / "nodes")
    shutil.rmtree(old, ignore_errors=True)
    _replace(dest / "meanings.json", meanings_text)
    _replace(dest / "index.json", _dumps(index))

    return ShardStats(
        nodes=total,
        meanings=len(meanings),
        shards=len(shards),
        bytes_meanings=len(meanings_text.encode()),
        bytes_nodes=sum(len(s.encode()) for s in shards),
        version=version,
    )


def _replace(path: Path, text: str) -> None:
    tmp = path.with_name(path.name + ".tmp")
    tmp.write_text(text, encoding="utf-8")
    tmp.replace(path)
