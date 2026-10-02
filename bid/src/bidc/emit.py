"""Emission: write the compiled graph to disk.

Two artifacts, because they answer different questions.

**`graph.json` — the DAG.** Nodes in a table, children by id, roots listed.
This is the compiled system: one entry per *distinct* node, so a shared subtree
appears once however many auctions reach it. It is the artifact to ship.

**`bids.json` — the flat expansion.** The same graph with every node written out
once per path that reaches it, in the exact `NodeRow` shape
`src/components/bridge/graph/schema.ts` already defines. This is a
compatibility artifact: it drops into the existing app with no code change, and
it is what you read when you want to see a specific auction spelled out. It is
also, necessarily, much bigger — writing a shared subtree once per occurrence is
precisely the duplication the DAG exists to avoid, so expansion is capped and
reports what it had to leave out.

Nothing is invented at emission time. `when` comes from the parsed constraint,
and `display`/`promises`/`why` come from the rule, so the output says exactly
what the source said.
"""

from __future__ import annotations

import json
import sqlite3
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
    """The fields of one node, in `NodeRow` spelling.

    Whose seat a call belongs to is deliberately *not* emitted. Seats alternate,
    so an opponent's call is exactly one at odd `path.count("/")` — derivable by
    any reader, and the UI already identifies the dimmed pass layer by its empty
    rule and empty promises (`isOppPass()`). Storing it would also collide
    confusingly with `call.kind`, which means something else entirely.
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


def emit_graph(graph: Graph, program: Program) -> dict:
    """The DAG: one entry per distinct node, children by id.

    This is the graph with its sharing kept explicit — a subtree reached by
    several auctions appears once and is referenced from each. `bids.json` is the
    same graph flattened to one row per path, which is what the app reads today.
    """
    nodes: dict[str, dict] = {}
    for i, n in sorted(graph.nodes.items()):
        # A compact row. `call` is the path segment rather than the three-field
        # object, and anything the reader can derive is left out: an empty rule,
        # an empty promise list, and a display string that is just the call
        # formatted.
        row: dict = {"call": n.call.segment}
        when = n.when.to_json()
        if when:
            row["when"] = when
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
        nodes[str(i)] = row

    return {
        "system": {
            "id": program.system_id,
            "name": program.system_name or program.system_id,
            "summary": program.system_summary,
        },
        "roots": graph.roots,
        "nodes": nodes,
    }


# --- the flat expansion ---------------------------------------------------

#: A hard stop so a mistake in the source cannot fill the disk. The expansion is
#: a convenience artifact; the DAG is the real one.
FLAT_CAP = 400_000


def emit_flat(graph: Graph, cap: int = FLAT_CAP) -> tuple[list[dict], int | None]:
    """Walk the DAG into path-keyed rows. Returns (rows, truncated_at)."""
    rows: list[dict] = []
    nodes = graph.nodes

    def walk(node_id: int, prefix: str) -> bool:
        """Returns False once the cap is hit."""
        n = nodes[node_id]
        path = f"{prefix}/{n.call.segment}" if prefix else n.call.segment
        if len(rows) >= cap:
            return False
        rows.append(node_payload(n) | {"path": path})
        return all(walk(child, path) for child in n.children)

    for root in graph.roots:
        if not walk(root, ""):
            return rows, len(rows)
    return rows, None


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
  promises_json TEXT NOT NULL,
  denies_json   TEXT
);
CREATE INDEX ix_parent ON bids(parent_path, ordinal);
CREATE INDEX ix_convention ON bids(convention_id) WHERE convention_id IS NOT NULL;
"""


def parent_of(path: str) -> str:
    """The parent auction path. Root openings return ''.

    Mirrors `graph/schema.ts::parentOf`, which is what the app's loader groups
    rows by.
    """
    i = path.rfind("/")
    return "" if i < 0 else path[:i]


def write_db(path: Path, rows: list[dict]) -> tuple[int, int]:
    """Write the SQLite mirror. Returns (bytes, row count)."""
    path.unlink(missing_ok=True)
    # A stale WAL/SHM pair from an earlier build would be read back as data.
    for suffix in ("-wal", "-shm"):
        path.with_name(path.name + suffix).unlink(missing_ok=True)

    db = sqlite3.connect(path)
    try:
        db.executescript(DB_SCHEMA)
        ordinals: dict[str, int] = {}
        payload = []
        for row in rows:
            parent = parent_of(row["path"])
            ordinal = ordinals.get(parent, 0)
            ordinals[parent] = ordinal + 1
            call = row["call"]
            is_bid = call["kind"] == "bid"
            payload.append(
                (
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
                    json.dumps(row["promises"], ensure_ascii=False),
                    json.dumps(row["denies"], ensure_ascii=False) if row.get("denies") else None,
                )
            )
        db.executemany(
            "INSERT INTO bids (path, parent_path, ordinal, call_kind, call_level,"
            " call_strain, display, why, followup, convention_id, instruction,"
            " priority, when_json, promises_json, denies_json)"
            " VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
            payload,
        )
        db.commit()
        count = db.execute("SELECT COUNT(*) FROM bids").fetchone()[0]
    finally:
        db.close()
    return path.stat().st_size, count


def write_json_lines(path: Path, rows: list[dict]) -> int:
    """Write a JSON array with one object per line.

    One row per line is what keeps the corpus diffable in git and greppable
    from the shell, which the existing authoring guide relies on.
    """
    parts = [json.dumps(r, ensure_ascii=False, separators=(",", ":")) for r in rows]
    text = "[\n" + ",\n".join(parts) + "\n]\n" if parts else "[]\n"
    path.write_text(text, encoding="utf-8")
    return len(text.encode("utf-8"))


def write_all(
    graph: Graph,
    program: Program,
    out_dir: Path,
    *,
    flat: bool = True,
    db: bool = True,
    dag: bool = True,
    cap: int = FLAT_CAP,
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

    gpath = out_dir / "graph.json"
    gtext = json.dumps(emit_graph(graph, program), ensure_ascii=False, separators=(",", ":"))
    gpath.write_text(gtext + "\n", encoding="utf-8")
    stats.bytes_graph = len(gtext.encode("utf-8"))

    if flat:
        rows, truncated = emit_flat(graph, cap)
        stats.flat_rows = len(rows)
        stats.flat_truncated_at = truncated
        stats.bytes_flat = write_json_lines(out_dir / "bids.json", rows)
        if db:
            stats.bytes_db, stats.db_rows = write_db(out_dir / "bids.db", rows)

    return stats


def fmt_bytes(n: int) -> str:
    if n < 1024:
        return f"{n}B"
    if n < 1024**2:
        return f"{n / 1024:.1f}KB"
    return f"{n / 1024**2:.1f}MB"


__all__ = [
    "OPPONENT",
    "SYSTEM",
    "EmitStats",
    "DB_SCHEMA",
    "emit_flat",
    "emit_graph",
    "parent_of",
    "write_db",
    "fmt_bytes",
    "node_payload",
    "write_all",
    "write_json_lines",
]
