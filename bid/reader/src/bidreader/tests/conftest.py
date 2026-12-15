"""Systems compiled for the reader's tests by running the compiler as a
program: `bidc`, or the one `BIDC` names."""

from __future__ import annotations

import os
import subprocess
from pathlib import Path

from bidreader.bidder import System, load_emitted

#: The `mini` system the compiler's own tests use (`bid/tests/fixtures/`). It has compile errors on
#: purpose, so `build` writes it with `--force`.
MINI = Path(__file__).resolve().parents[4] / "tests" / "fixtures" / "mini"


def bidc(*args: str, stdin: str | None = None) -> str:
    """`bidc` run on the folder holding `mini`; its standard output."""
    cmd = [os.environ.get("BIDC", "bidc"), "--src", str(MINI.parent), "--no-colour", *args]
    done = subprocess.run(cmd, input=stdin, capture_output=True, text=True)
    if done.returncode != 0:
        raise RuntimeError(f"{' '.join(cmd)}\n{done.stdout}{done.stderr}")
    return done.stdout


def emit(out: Path) -> tuple[Path, Path]:
    """`mini` compiled into `out` (`bidc emit`): its Python folder and its
    TypeScript folder."""
    py, ts = out / "py", out / "ts"
    bidc("emit", "--system", "mini", "--python-out", str(py), "--ts-out", str(ts))
    return py, ts


def mini(py: Path) -> System:
    """The compiled `mini`, from the Python folder `emit` wrote."""
    return load_emitted(py)["mini"].load()


def build(out: Path, *flags: str) -> Path:
    """`mini`'s tree of auctions written into `out` (`bidc build`), though it
    has compile errors; the folder holding `graph.json` and `bids.json`."""
    cmd = [os.environ.get("BIDC", "bidc"), "--src", str(MINI.parent), "--no-colour", "--jobs", "1"]
    cmd += ["build", "--out", str(out), "--force", *flags]
    done = subprocess.run(cmd, capture_output=True, text=True)
    if done.returncode not in (0, 1):
        raise RuntimeError(f"{' '.join(cmd)}\n{done.stdout}{done.stderr}")
    return out / "mini"
