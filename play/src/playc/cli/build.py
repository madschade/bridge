"""`playc build`: write each strategy's JSON and conformance cases, and the TypeScript."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path

from playc.conformance import board_cases, generate
from playc.core.compile import Compiled, conventions_dir, discover
from playc.export import typescript
from playc.export.strategy import to_json
from playc.runtime.bot import Bot

from .common import compile_reporting, strategy_ids

#: In the output directory: the fingerprint of everything a full build was made
#: from. A build whose fingerprint matches, with its outputs in place, is current.
FINGERPRINT = ".playc-fingerprint"

#: The `playc` package: every file of it goes into the fingerprint.
PACKAGE = Path(__file__).resolve().parents[1]


def _fingerprint(args) -> str:
    """A hash of everything a full build is made from: every strategy and
    convention, the compiler and both runtimes (the TypeScript is generated from
    and shipped with them), and the conformance seed."""
    h = hashlib.sha256()
    for f in sorted([*PACKAGE.rglob("*.py"), *PACKAGE.rglob("*.ts")]):
        h.update(f"compiler {f.relative_to(PACKAGE)}\n".encode() + f.read_bytes())
    src = args.src.resolve()
    for f in sorted(src.rglob("*.play")):
        h.update(f"source {f.relative_to(src)}\n".encode() + f.read_bytes())
    conventions = conventions_dir(src)
    for f in sorted(conventions.rglob("*.play")):
        h.update(f"convention {f.relative_to(conventions)}\n".encode() + f.read_bytes())
    h.update(f"seed {args.seed}".encode())
    return h.hexdigest()


def _outputs(args) -> list[Path]:
    """What a full build writes, to tell a current build from a partial one."""
    ids = discover(args.src)
    return [
        *(args.out / sid / name for sid in ids for name in ("strategy.json", "conformance.json")),
        *(args.out / "ts" / f"{name}.ts" for name in (*ids, "runtime", "index")),
    ]


def cmd_build(args) -> int:
    # A full build skips when nothing it is made from has changed. A build of
    # one strategy always runs, and leaves no fingerprint.
    marker = args.out / FINGERPRINT
    fingerprint = None if args.strategy else _fingerprint(args)
    if (
        fingerprint
        and not args.rebuild
        and marker.is_file()
        and marker.read_text().strip() == fingerprint
        and all(p.is_file() for p in _outputs(args))
    ):
        print(
            f"up to date in {args.out} (strategies and compiler unchanged); --rebuild to build anyway"
        )
        return 0
    marker.unlink(missing_ok=True)
    code = 0
    #: Every strategy built, and every one their look-aheads reach, for the
    #: TypeScript modules: a module imports the ones it looks ahead with.
    modules: dict[str, Compiled] = {}
    for sid in strategy_ids(args):
        compiled = compile_reporting(args.src, sid)
        if compiled.errors:
            print(f"FAIL  {sid}: not written")
            code = 1
            continue
        out = args.out / sid
        out.mkdir(parents=True, exist_ok=True)
        data = to_json(compiled)
        (out / "strategy.json").write_text(json.dumps(data, indent=2) + "\n")
        cases = generate(Bot(data), seed=args.seed)
        (out / "conformance.json").write_text(json.dumps(cases, indent=1) + "\n")
        print(f"wrote {out}/: strategy.json, conformance.json ({len(cases['cases'])} cases)")
        for other, strategy in compiled.library.items():
            modules.setdefault(other, Compiled(strategy, compiled.library))
    if modules:
        ts = typescript.write(args.out, modules, fresh=not args.strategy)
        print(f"wrote {args.out / 'ts'}/: runtime.ts, index.ts, {len(ts) - 2} strategy module(s)")
        (args.out / "boards.json").write_text(json.dumps(board_cases(), indent=1) + "\n")
    if fingerprint and code == 0:
        marker.write_text(fingerprint + "\n")
    return code
