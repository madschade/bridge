"""Writing a build's artifacts: `graph.json`, `bids.json` and `bids.db` together."""

from __future__ import annotations

from collections.abc import Iterable, Iterator
from dataclasses import dataclass
from pathlib import Path

from bidc.core.graph import Counts, Graph
from bidc.core.lang.program import Program

from .db import write_db
from .graph import write_graph
from .rows import FlatRow, FlatRows, write_json_lines


@dataclass(slots=True)
class WriteStats:
    system_id: str = ""
    distinct_nodes: int = 0
    flat_rows: int = 0
    flat_truncated_at: int | None = None
    by_kind: Counts | None = None
    bytes_graph: int = 0
    bytes_flat: int = 0
    bytes_db: int = 0
    db_rows: int = 0


def write_all(
    graph: Graph,
    program: Program,
    out_dir: Path,
    *,
    flat: bool = True,
    db: bool = True,
    dag: bool = True,
    cap: int | None = None,
) -> WriteStats:
    """Write the artifacts: the graph flat, the graph as a DAG, and the mirror.

    Three views of one graph, nothing else. Anything written here lands in a
    directory someone else owns, so a file with no reader does not belong.
    """
    out_dir.mkdir(parents=True, exist_ok=True)
    stats = WriteStats(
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

    def __init__(self, it: Iterable[FlatRow]) -> None:
        self.it = it
        self.n = 0

    def __iter__(self) -> Iterator[FlatRow]:
        for x in self.it:
            self.n += 1
            yield x
