"""`bidc stats`: the size and shape of a compiled graph."""

from __future__ import annotations

from dataclasses import dataclass

from bidc.core.graph import Graph
from bridgetypes.auction import parse_path

from .common import build, one_system


@dataclass(frozen=True, slots=True)
class PathTotals:
    """Counted root to leaf over the DAG."""

    #: Positions, counted once per path that reaches them.
    positions: int
    #: Root-to-leaf auctions.
    paths: int
    #: Those that reach a legal end, or the root again.
    finished: int

    @property
    def gaps(self) -> int:
        """Those that stop at a position with no rule."""
        return self.paths - self.finished


def path_totals(graph: Graph) -> PathTotals:
    """Root-to-leaf totals over the DAG, without materialising the expansion.

    Counted on the DAG rather than on `bids.json` for two reasons: the flat file
    can be capped, so a measurement taken from it would change with the cap, and
    a shared node is reached by many paths — each leaf has to be weighted by how
    many ways there are to arrive at it, which is what makes these numbers
    answer "how many auctions does the system see through to the end".

    Whether a leaf is finished is a property of the node, not of the path that
    reached it: `State.key()` includes the trailing-pass count, so every path
    arriving at one leaf has the same one.
    """

    nodes = graph.nodes
    seen_nodes: dict[str, int] = {}
    seen_leaves: dict[str, int] = {}
    seen_done: dict[str, int] = {}

    def walk(i: str) -> tuple[int, int, int]:
        """(nodes, leaves, finished leaves) in the subtree rooted here."""
        if i in seen_nodes:
            return seen_nodes[i], seen_leaves[i], seen_done[i]
        kids = nodes[i].children
        if not kids:
            total, leaves = 1, 1
            # A pass before anyone opens is resolved too: the next seat is at
            # the root again.
            a = parse_path(nodes[i].sample_path)
            done = 1 if a.finished or a.only_passes else 0
        else:
            total, leaves, done = 1, 0, 0
            for c in kids:
                t, lv, dn = walk(c)
                total += t
                leaves += lv
                done += dn
        seen_nodes[i], seen_leaves[i], seen_done[i] = total, leaves, done
        return total, leaves, done

    positions = paths = finished = 0
    for r in graph.roots:
        t, lv, dn = walk(r)
        positions += t
        paths += lv
        finished += dn
    return PathTotals(positions, paths, finished)


def cmd_stats(args) -> int:
    program, graph = build(one_system(args))
    counts = graph.counts()
    depths: dict[int, int] = {}
    for n in graph.nodes.values():
        d = n.sample_path.count("/") + 1
        depths[d] = depths.get(d, 0) + 1
    print(f"system        {program.system_id} — {program.system_name}")
    print(f"distinct      {len(graph.nodes)}")
    for k, v in counts._asdict().items():
        print(f"  {k:<11} {v}")
    print(f"shared        {graph.reused} subtree reuses")
    print(f"roots         {len(graph.roots)}")
    print("depth         " + " ".join(f"{d}:{c}" for d, c in sorted(depths.items())))

    # Completeness. Distinct from the gap count in `check`: that counts positions
    # with no rule, which says how much is left to write. This says how much of
    # the system plays through — what share of the auctions it can start it can
    # also finish. The two move in opposite directions, because writing a chapter
    # opens more frontier than it closes.
    t = path_totals(graph)
    pct = (100 * t.finished / t.paths) if t.paths else 0.0
    print()
    print(f"positions     {t.positions} (path-expanded; {len(graph.nodes)} distinct)")
    print(f"auctions      {t.paths} root-to-leaf")
    print(f"  finished    {t.finished}  ({pct:.1f}%) reach a legal end (or the root again)")
    print(f"  stop short  {t.gaps}  ({100 - pct:.1f}%) hit a position with no rule")
    return 0
