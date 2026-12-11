"""Systems exported for the reader's tests by running the compiler as a
program: `bidc`, or the one `BIDC` names."""

from __future__ import annotations

import os
import subprocess
from pathlib import Path

#: The `mini` system the compiler's own tests use (`bid/tests/fixtures/`). It has compile errors on
#: purpose (`export(..., errors_expected=True)`).
MINI = Path(__file__).resolve().parents[4] / "tests" / "fixtures" / "mini"


def export(src: Path, out: Path, *flags: str, errors_expected: bool = False) -> None:
    """Every system under `src` exported into `out`, one folder each. With
    `errors_expected`, a system with compile errors is exported anyway
    (`--force`), and `bidc` exits 1 to say it had them."""
    bidc = os.environ.get("BIDC", "bidc")
    cmd = [
        bidc,
        "--src",
        str(src),
        "--no-colour",
        "--jobs",
        "1",
        "export",
        "--to",
        str(out),
        "--create",
        *flags,
    ]
    if errors_expected:
        cmd.append("--force")
    done = subprocess.run(cmd, capture_output=True, text=True)
    if done.returncode not in ((0, 1) if errors_expected else (0,)):
        raise RuntimeError(f"{' '.join(cmd)}\n{done.stdout}{done.stderr}")
