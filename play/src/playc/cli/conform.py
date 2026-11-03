"""`playc conform`: check the runtimes against the built conformance cases."""

from __future__ import annotations

import json
import shutil
import subprocess
import sys

from playc.conformance import verify, verify_boards
from playc.export import typescript
from playc.runtime.bot import Bot


def cmd_conform(args) -> int:
    code = 0
    if args.runtime in ("py", "all"):
        for d in sorted(p for p in args.out.iterdir() if (p / "conformance.json").exists()):
            if args.strategy and d.name != args.strategy:
                continue
            bot = Bot(json.loads((d / "strategy.json").read_text()))
            problems = verify(bot, json.loads((d / "conformance.json").read_text()))
            for p in problems:
                print(f"  {p}")
            print(f"{'FAIL' if problems else 'PASS'}  {d.name} (py): {len(problems)} mismatch(es)")
            code |= 1 if problems else 0
        boards = args.out / "boards.json"
        if boards.exists() and not args.strategy:
            problems = verify_boards(json.loads(boards.read_text()))
            for p in problems:
                print(f"  {p}")
            print(f"{'FAIL' if problems else 'PASS'}  boards (py): {len(problems)} mismatch(es)")
            code |= 1 if problems else 0
    if args.runtime in ("ts", "all"):
        node = shutil.which("node")
        if node is None:
            print("FAIL  ts: node is not on PATH (22.18+ runs the .ts modules directly)")
            return 1
        if not (args.out / "ts" / "index.ts").exists():
            print(f"FAIL  ts: no compiled modules in {args.out / 'ts'}; run `playc build`")
            return 1
        cmd = [
            node,
            str(typescript.CONFORM),
            str(args.out),
            *([args.strategy] if args.strategy else []),
        ]
        sys.stdout.flush()
        code |= 1 if subprocess.run(cmd, check=False).returncode else 0
    return code
