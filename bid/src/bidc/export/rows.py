"""The per-auction rows, and `bids.json`, which writes them out.

The compiled graph with every node written out once per path that reaches it,
one row per path. It is what you read when you want to see a specific auction
spelled out. It is also, necessarily, much bigger than `graph.json` — writing a
shared subtree once per occurrence is precisely the duplication the DAG exists
to avoid, so the walk takes an optional cap and reports what it had to leave
out.

The rows are also what `bids.db` (`db.py`) and the sharded files (`shards.py`)
are made from.
"""

from __future__ import annotations

import json
from collections.abc import Iterable, Iterator
from pathlib import Path

from bidc.core.expand import Graph, OutNode


def node_payload(n: OutNode, *, include_path: bool = False) -> dict:
    """The fields of one node as a `bids.json` row.

    Whose seat a call belongs to is deliberately *not* emitted. Seats alternate,
    so an opponent's call is exactly one at odd `path.count("/")`, derivable by
    any reader.
    """
    row: dict = {
        "call": n.call.to_json(),
        "when": n.when.to_json(),
        "display": n.display,
        "promises": n.promises,
    }
    if n.denies:
        row["denies"] = n.denies
    if n.why:
        row["why"] = n.why
    if n.follow_up:
        row["followUp"] = n.follow_up
    if n.convention:
        row["conventionId"] = n.convention
    if n.instruction:
        row["instruction"] = n.instruction
    if n.priority is not None:
        row["priority"] = n.priority
    if include_path:
        row["path"] = n.sample_path
    return row


class FlatRows:
    """The DAG walked into path-keyed rows, one at a time, in walk order: each
    row before its children, siblings in the graph's order.

    `cap`, when given, is a hard stop on the row count; `truncated_at` says
    whether it was reached, once the walk is done. Nothing is accumulated, so a
    caller that writes each row as it comes holds one row at a time.
    """

    def __init__(self, graph: Graph, cap: int | None = None) -> None:
        self.graph = graph
        self.cap = cap
        self.truncated_at: int | None = None

    def __iter__(self) -> Iterator[dict]:
        nodes = self.graph.nodes
        count = 0
        stack = [(r, "") for r in reversed(self.graph.roots)]
        while stack:
            node_id, prefix = stack.pop()
            if self.cap is not None and count >= self.cap:
                self.truncated_at = count
                return
            n = nodes[node_id]
            path = f"{prefix}/{n.call.segment}" if prefix else n.call.segment
            count += 1
            yield node_payload(n) | {"path": path}
            stack.extend((c, path) for c in reversed(n.children))


def emit_flat(graph: Graph, cap: int | None = None) -> tuple[list[dict], int | None]:
    """Walk the DAG into path-keyed rows. Returns (rows, truncated_at).

    The whole expansion as a list; `write_all` streams `FlatRows` instead.
    """
    walk = FlatRows(graph, cap)
    rows = list(walk)
    return rows, walk.truncated_at


def parent_of(path: str) -> str:
    """The parent auction path. Root openings return ''."""
    i = path.rfind("/")
    return "" if i < 0 else path[:i]


def write_json_lines(path: Path, rows: Iterable[dict]) -> int:
    """Write a JSON array with one object per line, row by row. Returns the
    bytes written.

    One row per line is what keeps the output diffable in git and greppable
    from the shell.
    """
    written = 0
    first = True
    with path.open("w", encoding="utf-8") as f:
        for r in rows:
            text = ("[\n" if first else ",\n") + json.dumps(
                r, ensure_ascii=False, separators=(",", ":")
            )
            first = False
            f.write(text)
            written += len(text.encode("utf-8"))
        tail = "[]\n" if first else "\n]\n"
        f.write(tail)
        written += len(tail.encode("utf-8"))
    return written
