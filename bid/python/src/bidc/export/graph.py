"""`graph.json`: the compiled graph as a DAG.

Nodes in a table, children by id, roots listed. This is the compiled system: one
entry per *distinct* node, so a shared subtree appears once however many
auctions reach it. It is the artifact to ship.

A node's id is its number in walk order: depth first from the roots, each node
before its children, children in order, a shared node numbered where the walk
first meets it. Nodes are written in that order.

Nothing is invented at export time. `when` comes from the parsed constraint, and
`display`/`promises`/`why` come from the rule, so the output says exactly what
the source said.
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import TypedDict

from bidc.core.graph import Graph, OutNode
from bidc.core.lang.program import Program
from bridgetypes.artifacts import Graph as GraphDoc
from bridgetypes.artifacts import GraphNode, SystemHeader
from bridgetypes.when import When

from .rows import details


class _Shown(TypedDict, total=False):
    when: When
    display: str
    promises: list[str]


class _Links(TypedDict, total=False):
    next: list[str]


def walk_ids(graph: Graph) -> dict[str, int]:
    """Each node's number in walk order, by its compiler id."""
    ids: dict[str, int] = {}
    stack = list(reversed(graph.roots))
    while stack:
        i = stack.pop()
        if i in ids:
            continue
        ids[i] = len(ids)
        stack.extend(reversed(graph.nodes[i].children))
    return ids


def graph_row(n: OutNode, ids: dict[str, int]) -> GraphNode:
    """One node's entry in `graph.json`.

    A compact row. `call` is the path segment rather than the three-field object,
    and anything the reader can derive is left out: an empty rule, an empty
    promise list, and a display string that is just the call formatted.
    """
    shown = _Shown()
    if when := n.when.to_json():
        shown.update(_Shown(when=when))
    if n.display != n.call.display:
        shown.update(_Shown(display=n.display))
    if n.promises:
        shown.update(_Shown(promises=n.promises))
    links = _Links(next=[str(ids[c]) for c in n.children]) if n.children else _Links()
    return GraphNode(call=n.call.segment, **shown, **details(n), **links)


def _system_header(program: Program) -> SystemHeader:
    return SystemHeader(
        id=program.system_id,
        name=program.system_name or program.system_id,
        summary=program.system_summary,
    )


def emit_graph(graph: Graph, program: Program) -> GraphDoc:
    """The DAG: one entry per distinct node, children by id.

    This is the graph with its sharing kept explicit — a subtree reached by
    several auctions appears once and is referenced from each.
    """
    ids = walk_ids(graph)
    return GraphDoc(
        system=_system_header(program),
        roots=[str(ids[i]) for i in graph.roots],
        nodes={str(k): graph_row(graph.nodes[i], ids) for i, k in ids.items()},
    )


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

        ids = walk_ids(graph)
        put('{"system":' + dumps(_system_header(program)))
        put(',"roots":' + dumps([str(ids[i]) for i in graph.roots]) + ',"nodes":{')
        for i, k in ids.items():
            put(("," if k else "") + dumps(str(k)) + ":" + dumps(graph_row(graph.nodes[i], ids)))
        put("}}\n")
    return written
