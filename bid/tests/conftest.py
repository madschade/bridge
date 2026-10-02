"""Shared fixtures: the real compiled system, built once per test session.

Compiling SAYC takes a moment (every constraint is evaluated over 21,280 hand
classes), so the integration tests share one build rather than each doing their
own.
"""

from __future__ import annotations

from functools import cache
from pathlib import Path

import pytest

from bidc.cli import read_sources
from bidc.decl import Program
from bidc.expand import Graph, compile_program

SYSTEMS = Path(__file__).resolve().parents[1] / "systems"
SAYC = SYSTEMS / "sayc"


@cache
def _built() -> tuple[Program, Graph]:
    program, _ = read_sources(SAYC)
    return program, compile_program(program)


def compile_sayc() -> Graph:
    return _built()[1]


def sayc_program() -> Program:
    return _built()[0]


@pytest.fixture(scope="session")
def sayc() -> Graph:
    return compile_sayc()


@pytest.fixture(scope="session")
def program() -> Program:
    return sayc_program()
