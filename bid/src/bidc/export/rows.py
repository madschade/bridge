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
from typing import NamedTuple

from bidc.core.graph import Graph, OutNode
from bridgetypes.artifacts import Details, Meaning, Row


def details(n: OutNode) -> Details:
    """What a node says besides its call and constraint, each left out when empty."""
    out = Details()
    if n.denies:
        out.update(Details(denies=n.denies))
    if n.why:
        out.update(Details(why=n.why))
    if n.follow_up:
        out.update(Details(followUp=n.follow_up))
    if n.convention:
        out.update(Details(conventionId=n.convention))
    if n.instruction:
        out.update(Details(instruction=n.instruction))
    if n.priority is not None:
        out.update(Details(priority=n.priority))
    return out


def meaning(n: OutNode) -> Meaning:
    """What a node's call means, as `bids.json` and the shards write it.

    Whose seat a call belongs to is deliberately *not* written. Seats alternate,
    so an opponent's call is exactly one at odd `path.count("/")`, derivable by
    any reader.
    """
    return Meaning(
        call=n.call.to_json(),
        when=n.when.to_json(),
        display=n.display,
        promises=n.promises,
        **details(n),
    )


class FlatRow(NamedTuple):
    """One auction the system reaches, and the node its last call is."""

    path: str
    node: OutNode

    def to_json(self) -> Row:
        return Row(**meaning(self.node), path=self.path)


class FlatRows:
    """The DAG walked into one row per auction, one at a time, in walk order:
    each row before its children, siblings in the graph's order.

    `cap`, when given, is a hard stop on the row count; `truncated_at` says
    whether it was reached, once the walk is done. Nothing is accumulated, so a
    caller that writes each row as it comes holds one row at a time.
    """

    def __init__(self, graph: Graph, cap: int | None = None) -> None:
        self.graph = graph
        self.cap = cap
        self.truncated_at: int | None = None

    def __iter__(self) -> Iterator[FlatRow]:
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
            yield FlatRow(path, n)
            stack.extend((c, path) for c in reversed(n.children))


def emit_flat(graph: Graph, cap: int | None = None) -> tuple[list[Row], int | None]:
    """Walk the DAG into `bids.json`'s rows. Returns (rows, truncated_at).

    The whole expansion as a list; `write_all` streams `FlatRows` instead.
    """
    walk = FlatRows(graph, cap)
    rows = [r.to_json() for r in walk]
    return rows, walk.truncated_at


def parent_of(path: str) -> str:
    """The parent auction path. Root openings return ''."""
    i = path.rfind("/")
    return "" if i < 0 else path[:i]


def write_json_lines(path: Path, rows: Iterable[FlatRow]) -> int:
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
                r.to_json(), ensure_ascii=False, separators=(",", ":")
            )
            first = False
            f.write(text)
            written += len(text.encode("utf-8"))
        tail = "[]\n" if first else "\n]\n"
        f.write(tail)
        written += len(tail.encode("utf-8"))
    return written
