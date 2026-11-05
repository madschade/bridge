"""`graph.json`: the compiled graph as a DAG.

Nodes in a table, children by id, roots listed. This is the compiled system: one
entry per *distinct* node, so a shared subtree appears once however many
auctions reach it. It is the artifact to ship.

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


def graph_row(n: OutNode) -> GraphNode:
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
    links = _Links(next=n.children) if n.children else _Links()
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
    return GraphDoc(
        system=_system_header(program),
        roots=graph.roots,
        nodes={str(i): graph_row(n) for i, n in sorted(graph.nodes.items())},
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

        put('{"system":' + dumps(_system_header(program)))
        put(',"roots":' + dumps(graph.roots) + ',"nodes":{')
        for k, (i, n) in enumerate(sorted(graph.nodes.items())):
            put(("," if k else "") + dumps(str(i)) + ":" + dumps(graph_row(n)))
        put("}}\n")
    return written
