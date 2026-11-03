"""`bids.db`: the per-auction rows (`rows.py`) as a SQLite table.

One `bids` table keyed by path, indexed on `parent_path` (subtree fetches) and
`convention_id`. Structured fields live as JSON in TEXT columns. Built here so
the whole pipeline is one command (sqlite3 is in the stdlib).
"""

from __future__ import annotations

import json
import sqlite3
from collections.abc import Iterable, Iterator
from pathlib import Path

from .rows import parent_of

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
                    json.dumps(row["promises"], ensure_ascii=False),
                    json.dumps(row["denies"], ensure_ascii=False) if row.get("denies") else None,
                )

        db.executemany(
            "INSERT INTO bids (path, parent_path, ordinal, call_kind, call_level,"
            " call_strain, display, why, followup, convention_id, instruction,"
            " priority, when_json, promises_json, denies_json)"
            " VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
            payload(),
        )
        db.commit()
        count = db.execute("SELECT COUNT(*) FROM bids").fetchone()[0]
    finally:
        db.close()
    return path.stat().st_size, count
