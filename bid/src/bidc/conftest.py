"""Fixtures for every test under `bidc`: the `mini` system, compiled once per
session (`tests/support.py`)."""

from __future__ import annotations

import pytest

from bidc.core.expand import Graph
from bidc.core.lang.program import Program
from bidc.tests.support import MINI, build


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
