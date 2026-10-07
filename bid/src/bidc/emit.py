"""Emission: write the compiled graph to disk.

Two artifacts, because they answer different questions.

**`graph.json` — the DAG.** Nodes in a table, children by id, roots listed.
This is the compiled system: one entry per *distinct* node, so a shared subtree
appears once however many auctions reach it. It is the artifact to ship.

**`bids.json` — the flat expansion.** The same graph with every node written out
once per path that reaches it, one row per path. It is what you read when you
want to see a specific auction spelled out. It is also, necessarily, much bigger — writing a shared subtree once per occurrence is
precisely the duplication the DAG exists to avoid, so expansion takes an
optional cap and reports what it had to leave out.

Nothing is invented at emission time. `when` comes from the parsed constraint,
and `display`/`promises`/`why` come from the rule, so the output says exactly
what the source said.
"""

from __future__ import annotations

import json
import sqlite3
from collections.abc import Iterable, Iterator
from dataclasses import dataclass
from pathlib import Path

from .decl import Program
from .expand import OPPONENT, SYSTEM, Graph, OutNode


@dataclass(slots=True)
class EmitStats:
    system_id: str = ""
    distinct_nodes: int = 0
    flat_rows: int = 0
    flat_truncated_at: int | None = None
    by_kind: dict[str, int] | None = None
    bytes_graph: int = 0
    bytes_flat: int = 0
    bytes_db: int = 0
    db_rows: int = 0


# --- the DAG --------------------------------------------------------------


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
    if n.when_source:
        row["whenSource"] = n.when_source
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


def graph_row(n: OutNode) -> dict:
    """One node's entry in `graph.json`.

    A compact row. `call` is the path segment rather than the three-field object,
    and anything the reader can derive is left out: an empty rule, an empty
    promise list, and a display string that is just the call formatted.
    """
    row: dict = {"call": n.call.segment}
    when = n.when.to_json()
    if when:
        row["when"] = when
    if n.when_source:
        row["whenSource"] = n.when_source
    if n.display != n.call.display:
        row["display"] = n.display
    if n.promises:
        row["promises"] = n.promises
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
    if n.children:
        row["next"] = n.children
    return row


def _system_header(program: Program) -> dict:
    return {
        "id": program.system_id,
        "name": program.system_name or program.system_id,
        "summary": program.system_summary,
    }


def emit_graph(graph: Graph, program: Program) -> dict:
    """The DAG: one entry per distinct node, children by id.

    This is the graph with its sharing kept explicit — a subtree reached by
    several auctions appears once and is referenced from each.
    """
    return {
        "system": _system_header(program),
        "roots": graph.roots,
        "nodes": {str(i): graph_row(n) for i, n in sorted(graph.nodes.items())},
    }


def write_graph(path: Path, graph: Graph, program: Program) -> int:
    """Write `graph.json` node by node — the same document `emit_graph` builds,
    without holding all of it in memory. Returns the bytes written."""

    def dumps(v) -> str:
        return json.dumps(v, ensure_ascii=False, separators=(",", ":"))

    written = 0
    with path.open("w", encoding="utf-8") as f:

        def put(text: str) -> None:
            nonlocal written
            f.write(text)
            written += len(text.encode("utf-8"))

        put('{"system":' + dumps(_system_header(program)))
        put(',"roots":' + dumps(graph.roots) + ',"nodes":{')
        for k, (i, n) in enumerate(sorted(graph.nodes.items())):
            put(("," if k else "") + dumps(str(i)) + ":" + dumps(graph_row(n)))
        put("}}\n")
    return written


# --- the flat expansion ---------------------------------------------------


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


# --- the SQLite mirror ----------------------------------------------------

#: One `bids` table keyed by path, indexed on `parent_path` (subtree fetches) and
#: `convention_id`. Structured fields live as JSON in TEXT columns. Built here so
#: the whole pipeline is one command (sqlite3 is in the stdlib).
DB_SCHEMA = """
CREATE TABLE bids (
  path          TEXT PRIMARY KEY,
  parent_path   TEXT NOT NULL,
  ordinal       INTEGER NOT NULL,
  call_kind     TEXT NOT NULL,
  call_level    INTEGER,
  call_strain   TEXT,
  display       TEXT NOT NULL,
  why           TEXT,
  followup      TEXT,
  convention_id TEXT,
  instruction   TEXT,
  priority      INTEGER,
  when_json     TEXT NOT NULL,
  when_source   TEXT,
  promises_json TEXT NOT NULL,
  denies_json   TEXT
);
CREATE INDEX ix_parent ON bids(parent_path, ordinal);
CREATE INDEX ix_convention ON bids(convention_id) WHERE convention_id IS NOT NULL;
"""


def parent_of(path: str) -> str:
    """The parent auction path. Root openings return ''."""
    i = path.rfind("/")
    return "" if i < 0 else path[:i]


def write_db(path: Path, rows: Iterable[dict]) -> tuple[int, int]:
    """Write the SQLite mirror. Returns (bytes, row count).

    `rows` are consumed one at a time, in walk order (`FlatRows`): each row
    before its children. That order is what lets a sibling's ordinal come from
    a counter per depth rather than a table of every parent.
    """
    path.unlink(missing_ok=True)
    # A stale WAL/SHM pair from an earlier build would be read back as data.
    for suffix in ("-wal", "-shm"):
        path.with_name(path.name + suffix).unlink(missing_ok=True)

    db = sqlite3.connect(path)
    try:
        db.executescript(DB_SCHEMA)

        def payload() -> Iterator[tuple]:
            # next_ordinal[d]: the ordinal the next row at depth d takes. A row
            # at depth d starts its children's count afresh.
            next_ordinal: list[int] = []
            for row in rows:
                parent = parent_of(row["path"])
                depth = row["path"].count("/")
                while len(next_ordinal) <= depth + 1:
                    next_ordinal.append(0)
                ordinal = next_ordinal[depth]
                next_ordinal[depth] += 1
                next_ordinal[depth + 1] = 0
                call = row["call"]
                is_bid = call["kind"] == "bid"
                yield (
                    row["path"],
                    parent,
                    ordinal,
                    call["kind"],
                    call["level"] if is_bid else None,
                    call["strain"] if is_bid else None,
                    row["display"],
                    row.get("why"),
                    row.get("followUp"),
                    row.get("conventionId"),
                    row.get("instruction"),
                    row.get("priority"),
                    json.dumps(row["when"], ensure_ascii=False),
                    row.get("whenSource"),
                    json.dumps(row["promises"], ensure_ascii=False),
                    json.dumps(row["denies"], ensure_ascii=False) if row.get("denies") else None,
                )

        db.executemany(
            "INSERT INTO bids (path, parent_path, ordinal, call_kind, call_level,"
            " call_strain, display, why, followup, convention_id, instruction,"
            " priority, when_json, when_source, promises_json, denies_json)"
            " VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
            payload(),
        )
        db.commit()
        count = db.execute("SELECT COUNT(*) FROM bids").fetchone()[0]
    finally:
        db.close()
    return path.stat().st_size, count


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


def write_all(
    graph: Graph,
    program: Program,
    out_dir: Path,
    *,
    flat: bool = True,
    db: bool = True,
    dag: bool = True,
    cap: int | None = None,
) -> EmitStats:
    """Write the artifacts: the graph flat, the graph as a DAG, and the mirror.

    Three views of one graph, nothing else. Anything written here lands in a
    directory someone else owns, so a file with no reader does not belong.
    """
    out_dir.mkdir(parents=True, exist_ok=True)
    stats = EmitStats(
        system_id=program.system_id,
        distinct_nodes=len(graph.nodes),
        by_kind=graph.counts(),
    )

    # Each file is written as the graph is walked, a row at a time: the flat
    # expansion runs to millions of rows, and holding them all (as rows, then as
    # text) would cost several times the graph itself. The walk is repeated per
    # file rather than kept.
    stats.bytes_graph = write_graph(out_dir / "graph.json", graph, program)

    if flat:
        walk = FlatRows(graph, cap)
        counted = _Counted(walk)
        stats.bytes_flat = write_json_lines(out_dir / "bids.json", counted)
        stats.flat_rows = counted.n
        stats.flat_truncated_at = walk.truncated_at
        if db:
            stats.bytes_db, stats.db_rows = write_db(out_dir / "bids.db", FlatRows(graph, cap))

    return stats


class _Counted:
    """An iterable that counts what passes through it."""

    def __init__(self, it: Iterable[dict]) -> None:
        self.it = it
        self.n = 0

    def __iter__(self) -> Iterator[dict]:
        for x in self.it:
            self.n += 1
            yield x


def fmt_bytes(n: int) -> str:
    if n < 1024:
        return f"{n}B"
    if n < 1024**2:
        return f"{n / 1024:.1f}KB"
    return f"{n / 1024**2:.1f}MB"


__all__ = [
    "DB_SCHEMA",
    "OPPONENT",
    "SYSTEM",
    "EmitStats",
    "FlatRows",
    "emit_flat",
    "emit_graph",
    "fmt_bytes",
    "graph_row",
    "node_payload",
    "parent_of",
    "write_all",
    "write_db",
    "write_graph",
    "write_json_lines",
]
