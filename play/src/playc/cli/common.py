"""What the commands share: where strategies live, and compiling one."""

from __future__ import annotations

import sys
from pathlib import Path

from playc.core.compile import Compiled, compile_strategy, discover

ROOT = Path(__file__).resolve().parents[3]
#: One directory per strategy, `strategies/<id>/*.play`, each compiled to its
#: own `out/<id>/`.
DEFAULT_SRC = ROOT / "strategies"
DEFAULT_OUT = ROOT / "out"


def compile_reporting(src: Path, sid: str, choices: dict[str, str] | None = None) -> Compiled:
    """Compile one strategy, printing its diagnostics to stderr."""
    compiled = compile_strategy(src, sid, choices)
    for d in compiled.diagnostics:
        print(d.render(), file=sys.stderr)
    return compiled


def strategy_ids(args) -> list[str]:
    """The strategy a command names, or every one."""
    return [args.strategy] if getattr(args, "strategy", None) else discover(args.src)
