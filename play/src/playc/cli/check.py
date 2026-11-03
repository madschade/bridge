"""`playc check`: compile strategies and report."""

from __future__ import annotations

from .common import compile_reporting, strategy_ids


def cmd_check(args) -> int:
    code = 0
    for sid in strategy_ids(args):
        compiled = compile_reporting(args.src, sid)
        failed = compiled.errors or (args.strict and compiled.warnings)
        status = "FAIL" if failed else "PASS"
        print(
            f"{status}  {sid}: {len(compiled.errors)} error(s), {len(compiled.warnings)} warning(s)"
        )
        code |= 1 if failed else 0
    return code
