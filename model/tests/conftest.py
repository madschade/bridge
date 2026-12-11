"""A one-opening system and a small corpus, shared by the tests."""

from __future__ import annotations

import os
import subprocess
from collections.abc import Iterator
from dataclasses import dataclass
from pathlib import Path

import pytest

from bridgesim.core.library import Library
from deals.core.corpus import Corpus, build

TINY = """\
system tiny
  name Tiny
  summary A test fixture.

open
  cover
  1S    hcp 12+, S 5+   priority 1
  pass  priority -1   else
"""


def export_systems(src: Path, out: Path) -> None:
    """Every system under `src` exported into `out` by the compiler, run as a
    program: `bidc`, or the one `BIDC` names."""
    bidc = os.environ.get("BIDC", "bidc")
    cmd = [
        bidc,
        "--src",
        str(src),
        "--no-colour",
        "--jobs",
        "1",
        "export",
        "--all",
        "--to",
        str(out),
        "--create",
    ]
    done = subprocess.run(cmd, capture_output=True, text=True)
    if done.returncode != 0:
        raise RuntimeError(f"{' '.join(cmd)}\n{done.stdout}{done.stderr}")


#: Boards in the small corpus.
BOARDS = 24


@dataclass(frozen=True, slots=True)
class Fixture:
    root: Path
    corpus: Corpus
    library: Library


@pytest.fixture(scope="session")
def setup(tmp_path_factory) -> Iterator[Fixture]:
    root = tmp_path_factory.mktemp("model")
    (root / "src" / "tiny").mkdir(parents=True)
    (root / "src" / "tiny" / "tiny.bid").write_text(TINY)
    export_systems(root / "src", root / "out" / "systems")
    build(BOARDS, path=root / "deals.db")
    lib = Library(root / "out")
    with Corpus(root / "deals.db") as corpus:
        yield Fixture(root, corpus, lib)
    lib.close()
