"""What the commands share: where systems live, compiling one, and reporting it."""

from __future__ import annotations

from pathlib import Path

from bidc.core.expand import Expander
from bidc.core.graph import Graph
from bidc.core.lang.errors import SourceError
from bidc.core.lang.program import Program
from bidc.core.lang.sources import discover_systems, read_sources
from bidc.core.parallel import compile_parallel

#: The `bid/` folder: the systems, `out/` and the editor extension.
ROOT = Path(__file__).resolve().parents[4]
#: One directory per bidding system, `systems/<id>/*.bid`, each compiled to its
#: own `out/<id>/`.
DEFAULT_SRC = ROOT / "systems"
DEFAULT_OUT = ROOT / "out"

RED, YEL, DIM, BOLD, OFF = "\033[31m", "\033[33m", "\033[2m", "\033[1m", "\033[0m"

#: Worker processes for a compile; None means one per CPU. Set by `--jobs`.
JOBS: int | None = None


def palette(enabled: bool):
    if enabled:
        return RED, YEL, DIM, BOLD, OFF
    return "", "", "", "", ""


def build_expander(src_dir: Path) -> tuple[Program, Expander]:
    """Compile one system, keeping the expander: one worker per opening, unless
    `--jobs 1` asks for a single process."""

    program, _ = read_sources(src_dir)
    if JOBS == 1:
        ex = Expander(program)
        ex.run()
        return program, ex
    return program, compile_parallel(src_dir, program, JOBS).expander


def build(src_dir: Path, *, colour: bool = True) -> tuple[Program, Graph]:
    program, ex = build_expander(src_dir)
    return program, ex.graph


def report(graph: Graph, *, colour: bool = True, limit: int = 25) -> int:
    red, yel, dim, bold, off = palette(colour)
    errors, warnings = graph.errors, graph.warnings
    infos = graph.infos

    for d in errors[:limit]:
        print(f"{red}{d.render()}{off}\n")
    if len(errors) > limit:
        print(f"{dim}… and {len(errors) - limit} more errors{off}\n")
    for d in warnings[:limit]:
        print(f"{yel}{d.render()}{off}\n")
    if len(warnings) > limit:
        print(f"{dim}… and {len(warnings) - limit} more warnings{off}\n")
    for d in infos:
        print(f"{dim}{d.render()}{off}\n")

    counts = graph.counts()
    print(
        f"{bold}{len(graph.nodes)}{off} distinct nodes "
        f"({counts.system} system, {counts.opponent} opponent) · "
        f"{graph.reused} shared subtrees"
    )
    status = f"{red}FAIL{off}" if errors else f"\033[32mPASS{off}" if colour else "PASS"
    print(f"{status}  {len(errors)} error(s), {len(warnings)} warning(s)")
    return 1 if errors else 0


def label(src: Path, many: bool, enabled: bool) -> None:
    if many:
        _, _, _, bold, off = palette(enabled)
        print(f"{bold}── {src.name}{off}")


def one_system(args) -> Path:
    """The system `explain`, `stats`, `export` and `conform` act on."""
    systems = discover_systems(args.src)
    if getattr(args, "system", None):
        for s in systems:
            if s.name == args.system:
                return s
        names = ", ".join(s.name for s in systems)
        raise SourceError(None, f"no system named {args.system!r}", f"have: {names}")
    if len(systems) > 1:
        names = ", ".join(s.name for s in systems)
        raise SourceError(None, "several systems available", f"pass --system <id>; have: {names}")
    return systems[0]


def fmt_bytes(n: int) -> str:
    if n < 1024:
        return f"{n}B"
    if n < 1024**2:
        return f"{n / 1024:.1f}KB"
    return f"{n / 1024**2:.1f}MB"
