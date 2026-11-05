"""Integration tests: the real systems under `systems/`.

Opt-in, with `just test-systems`, because a real system is data rather than a
test fixture. Everything that can be checked on a small fixture is checked in
the unit tests instead; what is here is only meaningful over a real system's
own content.
"""

from __future__ import annotations

import pytest

from bidc.conform import run_system
from bidc.core.graph import Level
from bidc.core.lang.guard import parse_guard
from bidc.core.matcher import vocabulary
from bidc.tests.support import SYSTEMS, build

pytestmark = pytest.mark.integration

SYSTEM_DIRS = sorted(p for p in SYSTEMS.iterdir() if p.is_dir())


@pytest.fixture(scope="module", params=SYSTEM_DIRS, ids=lambda p: p.name)
def system(request):
    return build(request.param)


def test_the_system_compiles_without_errors(system):
    _, graph, _ = system
    errors = [d for d in graph.diagnostics if d.level is Level.ERROR]
    assert not errors, f"{len(errors)} error(s), e.g. {errors[0].message}"


def test_compiled_prose_is_never_truncated(system):
    """Every `why` ends in sentence punctuation.

    A truncated sentence is the only visible symptom of a line-reader fault, so
    it is worth asserting over a whole system rather than on one example.
    """
    _, graph, _ = system
    bad = [
        (n.sample_path, n.why[-40:])
        for n in graph.nodes.values()
        # A sentence may close inside parentheses: "(... regardless.)"
        if n.why and not n.why.rstrip().rstrip(")").endswith((".", "!", "?", ":"))
    ]
    assert not bad, f"prose stops mid-sentence: {bad[:3]}"


def test_every_condition_the_system_uses_is_recognised(system):
    """Nothing in `systems/` relies on a condition that has quietly stopped being
    matched.

    Read off the parsed guards rather than grepping the sources — a prose line can
    wrap onto one that begins "on whether this hand is a maximum", and the parser
    is the only thing that knows which `on` is a declaration.
    """

    program, _, _ = system
    used = {
        words[0]
        for rs in program.situations
        for clause in parse_guard(rs.guard, rs.loc).clauses
        if (words := clause.split())
    }
    assert used, "no situations in the system"
    assert used <= set(vocabulary()), (
        f"conditions used but not matched: {sorted(used - set(vocabulary()))}"
    )


@pytest.mark.parametrize("system_dir", SYSTEM_DIRS, ids=lambda p: p.name)
def test_the_system_conforms_to_its_specification(system_dir):
    """Every case in `systems/<id>/conformance/` passes, or is marked `known`;
    and none marked `known` has started passing without the mark being removed.
    A system with no cases has nothing to check."""

    outcomes = run_system(system_dir)
    failed = [o for o in outcomes if not o.passed and not o.case.known]
    fixed = [o for o in outcomes if o.passed and o.case.known]
    assert not failed, "\n".join(f"{o.case.loc} {o.case.title}: {o.failures}" for o in failed)
    assert not fixed, "now passing, remove `known`: " + ", ".join(str(o.case.loc) for o in fixed)
