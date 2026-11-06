"""`bidc runtime`: write the TypeScript bidding runtime and its conformance
cases into a directory, or check both runtimes against the cases there.

    bidc runtime --out .bridge/bid           →  runtime.ts, conformance.json
    bidc runtime --out .bridge/bid --check   →  PASS lines for Python and TypeScript
"""

from __future__ import annotations

import json
import shutil
import subprocess
import sys

from bidc.export import runtime


def cmd_runtime(args) -> int:
    if not args.check:
        written = runtime.write(args.out, seed=args.seed)
        print(f"wrote {args.out}/: {', '.join(p.name for p in written)}")
        return 0
    cases = args.out / runtime.CASES
    if not cases.is_file():
        print(f"FAIL  no {cases}; run `bidc runtime --out {args.out}` first")
        return 1
    problems = runtime.verify(json.loads(cases.read_text()))
    for p in problems[:20]:
        print(f"  {p}")
    print(f"{'FAIL' if problems else 'PASS'}  bid runtime (py): {len(problems)} mismatch(es)")
    code = 1 if problems else 0
    node = shutil.which("node")
    if node is None:
        print("FAIL  ts: node is not on PATH (22.18+ runs the .ts modules directly)")
        return 1
    sys.stdout.flush()
    done = subprocess.run([node, str(runtime.CONFORM), str(args.out)], check=False)
    return code | (1 if done.returncode else 0)
