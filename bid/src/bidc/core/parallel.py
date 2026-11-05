"""Compile a system in parallel, splitting the work where it is.

A job compiles the subtree below one position. It starts as one job per
opening; a job that grows past its node budget hands each position it has not
yet started to a job of its own, and the pool keeps refilling until no work is
left. So the large subtrees are broken up wherever they are large, and the small
ones stay whole, with all their sharing.

Node ids are derived from content — the position and the call — so every job
that builds a node builds it with the same id, and merging is combining: a node
two jobs both built is kept once. When copies differ, the one with the longer
children list wins: a job that delegated a position left that node's children
empty, and the job it delegated to filled them in. Each job's nodes are merged
as soon as it finishes, so the parent never holds more than one job's result
beside the graph. The result does not depend on
where the splits fell; the test suite checks it against a single process.

The parent checks the root once (the proofs over all the openings together).
Workers drop each node's cached hand mask before returning: it is a
compile-time cache, 2.7 KB a node, that nothing reads after compilation.
"""

from __future__ import annotations

import os
from concurrent.futures import FIRST_COMPLETED, ProcessPoolExecutor, wait
from pathlib import Path

from bidc.core.lang.program import Program
from bidc.core.lang.sources import read_sources

from .expand import Diagnostic, Expander, Graph

#: Nodes a job builds before it starts delegating.
BUDGET = 30_000

_PROGRAMS: dict[tuple[Path, int | None], Program] = {}


def _program(src_dir: Path, max_depth: int | None) -> Program:
    """The parsed system, once per worker process."""

    key = (src_dir, max_depth)
    if key not in _PROGRAMS:
        program, _ = read_sources(src_dir)
        if max_depth is not None:
            program.max_depth = max_depth
        _PROGRAMS[key] = program
    return _PROGRAMS[key]


def _compile_job(args: tuple[Path, tuple[str, ...], int | None, int]) -> dict:
    """Worker: compile the subtree below the position `prefix` leads to."""
    src_dir, prefix, max_depth, budget = args
    ex = Expander(_program(src_dir, max_depth))
    ex.prefix = prefix
    ex.budget = budget
    ex.expand_root()
    for node in ex.graph.nodes.values():
        if not node.when.is_any():
            object.__setattr__(node.when, "_mask", None)
    return {
        "prefix": prefix,
        "nodes": ex.graph.nodes,
        "diagnostics": ex.graph.diagnostics,
        "reused": ex.graph.reused,
        "unfinished": ex.unfinished,
        "gap_positions": ex.gap_positions,
        "partial": ex.partial,
        "else_used": ex._else_used,
        "rule_made": ex._rule_made,
        "depth_capped": ex.depth_capped,
        "delegated": ex.delegated,
    }


def compile_parallel(
    src_dir: Path,
    program: Program,
    jobs: int | None = None,
    max_depth: int | None = None,
    budget: int = BUDGET,
) -> Expander:
    """Compile `program` (read from `src_dir`) across worker processes.

    Returns an expander holding the merged graph, with `finish()` already run,
    so callers see the same thing a single-process `Expander.run()` gives.
    `max_depth` overrides the system's own limit, for a quicker check.
    """
    if max_depth is not None:
        program.max_depth = max_depth

    # The root, once: emits the openings and runs the proofs over all of them.
    root = Expander(program)
    root.no_recurse = True
    root.expand_root()
    segments = [root.graph.nodes[i].call.segment for i in root.graph.roots]

    graph = Graph()
    conflicts = 0

    def take_nodes(nodes: dict) -> None:
        # Merged as each job finishes, so only one job's nodes are ever held
        # besides the graph itself. The result does not depend on arrival order:
        # copies of a node differ only where one is a job's partial copy (fewer
        # children, a subset), and the fuller one wins either way.
        nonlocal conflicts
        for nid, node in nodes.items():
            have = graph.nodes.get(nid)
            if have is None or len(node.children) > len(have.children):
                graph.nodes[nid] = node
            elif not set(node.children) <= set(have.children):
                # Neither copy is a part of the other: two full compiles of one
                # position disagree, which content ids should make impossible.
                # (A job's copies of the nodes on its path hold only the path's
                # child — a part, not a conflict.)
                conflicts += 1

    # Everything but the nodes is small; it is kept and combined in prefix order
    # below, so diagnostics and gap examples come out the same on every run.
    parts: list[dict] = []
    with ProcessPoolExecutor(max_workers=jobs or os.cpu_count() or 1) as pool:
        pending = {pool.submit(_compile_job, (src_dir, (s,), max_depth, budget)) for s in segments}
        while pending:
            done, pending = wait(pending, return_when=FIRST_COMPLETED)
            for future in done:
                part = future.result()
                take_nodes(part.pop("nodes"))
                parts.append(part)
                for path in part["delegated"]:
                    prefix = tuple(path.split("/"))
                    pending.add(pool.submit(_compile_job, (src_dir, prefix, max_depth, budget)))

    parts.sort(key=lambda p: p["prefix"])
    merged = Expander(program)
    seen: set[tuple] = set()

    def keep(d: Diagnostic) -> None:
        key = (d.level, d.message, d.loc)
        if key not in seen:
            seen.add(key)
            graph.diagnostics.append(d)

    for d in root.graph.diagnostics:
        keep(d)

    for part in parts:
        graph.reused += part["reused"]
        for d in part["diagnostics"]:
            keep(d)
        for gap, pos in zip(part["unfinished"], part["gap_positions"], strict=True):
            if pos not in merged._gap_positions:
                merged._gap_positions.add(pos)
                merged.unfinished.append(gap)
                merged.gap_positions.append(pos)
        merged.depth_capped.extend(part["depth_capped"])
        for loc, (rs, n, path, gap) in part["partial"].items():
            entry = merged.partial.setdefault(loc, [rs, 0, path, gap])
            entry[1] += n
        for loc, (r, call, path, by, made) in part["rule_made"].items():
            entry = merged._rule_made.setdefault(loc, [r, call, path, by, False])
            entry[4] = entry[4] or made
        for loc, (r, call, path, used) in part["else_used"].items():
            entry = merged._else_used.setdefault(loc, [r, call, path, False])
            entry[3] = entry[3] or used

    graph.roots = list(root.graph.roots)

    # Drop what the kept copies no longer reach.
    reached: set[str] = set()
    stack = list(graph.roots)
    while stack:
        i = stack.pop()
        if i in reached:
            continue
        reached.add(i)
        stack.extend(graph.nodes[i].children)
    for i in [i for i in graph.nodes if i not in reached]:
        del graph.nodes[i]

    merged.graph = graph
    merged.merge_conflicts = conflicts
    merged.jobs_run = len(parts)
    merged._seen_diag = {(d.level, d.message, d.loc) for d in graph.diagnostics}
    merged.finish()
    return merged
