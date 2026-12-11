"""What the tests share: the fixture systems, and compiling one once.

The unit tests run on `fixtures/mini`, not on SAYC. A real system is data, and
tests that depend on data break when the data changes for good reasons. `mini`
exercises every feature the artifact tests check.

SAYC is compiled only by the opt-in integration tests in `test_systems.py`.
"""

from __future__ import annotations

from functools import cache
from pathlib import Path

from bidc.core.expand import Expander
from bidc.core.graph import Graph
from bidc.core.lang.program import Program
from bidc.core.lang.sources import read_sources

HERE = Path(__file__).resolve().parent
#: Shared with the Lean compiler's tests, in `bid/tests/fixtures/`.
FIXTURES = HERE.parents[3] / "tests" / "fixtures"
MINI = FIXTURES / "mini"
SNAPSHOTS = HERE / "snapshots"
#: The real systems: `bid/systems`.
SYSTEMS = HERE.parents[3] / "systems"


@cache
def build(src: Path) -> tuple[Program, Graph, frozenset[str]]:
    """Compile a system directory once: the program, the graph, and the paths
    the compiler reported as gaps — all from the same run."""
    program, _ = read_sources(src)
    ex = Expander(program)
    graph = ex.run()
    return program, graph, frozenset(g.path for g in ex.records.gaps)
