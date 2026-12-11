"""Compile a system across worker processes.

A job compiles the subtree below one position (`Job`). There is one job per
opening to start with. A job past its node budget leaves each position it has
not started to a job of its own, so a large subtree is split where it is large,
and a small one is compiled whole.

A node's id depends only on its position and its call, so a node two jobs
both built has one id and is kept once. Where copies differ, the one with more
children wins: a job that left a position to another has that node's children
empty. Each job's nodes are merged as it finishes. The parent compiles the
openings once, with the checks over all of them, and merges each job's
diagnostics and `Records` in prefix order, so the result is the same however
the work was split. Workers drop each node's cached masks before returning.
"""

from __future__ import annotations

import os
from concurrent.futures import FIRST_COMPLETED, ProcessPoolExecutor, wait
from dataclasses import dataclass
from pathlib import Path

from bidc.core.lang.program import Program
from bidc.core.lang.sources import read_sources

from .expand import Expander, Job
from .graph import Diagnostic, OutNode
from .records import Records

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


@dataclass(slots=True)
class JobResult:
    """What one job compiled, for the parent to merge."""

    prefix: tuple[str, ...]
    nodes: dict[str, OutNode]
    diagnostics: list[Diagnostic]
    reused: int
    records: Records
    #: Positions this job handed to jobs of their own.
    delegated: list[str]


def _compile_job(args: tuple[Path, tuple[str, ...], int | None, int]) -> JobResult:
    """Worker: compile the subtree below the position `prefix` leads to."""
    src_dir, prefix, max_depth, budget = args
    ex = Expander(_program(src_dir, max_depth), Job(prefix=prefix, budget=budget))
    ex.expand_root()
    for node in ex.graph.nodes.values():
        node.when.drop_masks()
    return JobResult(
        prefix=prefix,
        nodes=ex.graph.nodes,
        diagnostics=ex.graph.diagnostics,
        reused=ex.graph.reused,
        records=ex.records,
        delegated=ex.delegated,
    )


@dataclass(frozen=True, slots=True)
class Parallel:
    """A parallel compile: the expander holding the merged graph, how many jobs
    ran, and how many nodes two jobs built differently."""

    expander: Expander
    jobs_run: int
    merge_conflicts: int


def compile_parallel(
    src_dir: Path,
    program: Program,
    jobs: int | None = None,
    max_depth: int | None = None,
    budget: int = BUDGET,
) -> Parallel:
    """Compile `program` (read from `src_dir`) across worker processes.

    The expander holds the merged graph, with `finish()` already run, as a
    single-process `Expander.run()` leaves it.
    `max_depth` overrides the system's own limit, for a quicker check.
    """
    if max_depth is not None:
        program.max_depth = max_depth

    # The root, once: emits the openings and runs the proofs over all of them.
    root = Expander(program, Job(no_recurse=True))
    root.expand_root()
    segments = [root.graph.nodes[i].call.segment for i in root.graph.roots]

    merged = Expander(program)
    graph = merged.graph
    conflicts = 0

    def take_nodes(nodes: dict[str, OutNode]) -> None:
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
    parts: list[JobResult] = []
    with ProcessPoolExecutor(max_workers=jobs or os.cpu_count() or 1) as pool:
        pending = {pool.submit(_compile_job, (src_dir, (s,), max_depth, budget)) for s in segments}
        while pending:
            done, pending = wait(pending, return_when=FIRST_COMPLETED)
            for future in done:
                part = future.result()
                take_nodes(part.nodes)
                part.nodes = {}
                parts.append(part)
                for path in part.delegated:
                    prefix = tuple(path.split("/"))
                    pending.add(pool.submit(_compile_job, (src_dir, prefix, max_depth, budget)))

    parts.sort(key=lambda p: p.prefix)
    for d in root.graph.diagnostics:
        merged.report(d)
    for part in parts:
        graph.reused += part.reused
        for d in part.diagnostics:
            merged.report(d)
        merged.records.absorb(part.records)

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

    merged.finish()
    return Parallel(merged, jobs_run=len(parts), merge_conflicts=conflicts)
