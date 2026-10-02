"""Shared fixtures: a small fixture system, compiled once per test session.

The unit tests run on `fixtures/mini`, not on SAYC. A real system is data, and
tests that depend on data break when the data changes for good reasons — and
SAYC takes minutes to compile. `mini` exercises every feature the artifact tests
check and compiles in well under a second.

SAYC is compiled only by the opt-in integration tests in `test_systems.py`.
"""

from __future__ import annotations

from functools import cache
from pathlib import Path

import pytest

from bidc.cli import read_sources
from bidc.decl import Program
from bidc.expand import Expander, Graph

HERE = Path(__file__).resolve().parent
MINI = HERE / "fixtures" / "mini"
SYSTEMS = HERE.parents[0] / "systems"


@cache
def build(src: Path) -> tuple[Program, Graph, frozenset[str]]:
    """Compile a system directory once: the program, the graph, and the paths
    the compiler reported as gaps — all from the same run."""
    program, _ = read_sources(src)
    ex = Expander(program)
    graph = ex.run()
    return program, graph, frozenset(path for _, path in ex.unfinished)


@pytest.fixture(scope="session")
def program() -> Program:
    return build(MINI)[0]


@pytest.fixture(scope="session")
def compiled() -> Graph:
    return build(MINI)[1]


@pytest.fixture(scope="session")
def gaps() -> frozenset[str]:
    """Positions the compiler reports as having no rule."""
    return build(MINI)[2]
