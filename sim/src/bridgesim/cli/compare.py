"""`bridgesim compare`: a duplicate match between two teams."""

from __future__ import annotations

import json
import sys

from bridgesim.core.library import Library
from bridgesim.core.match import Report, TeamStats, run_matches

from .common import double_dummy


def cmd_compare(args) -> int:
    lib = Library(args.out)
    dd = set(args.double_dummy)
    a, b = double_dummy(args.a, "a" in dd), double_dummy(args.b, "b" in dd)
    report = Report(TeamStats(a), TeamStats(b))
    for m in run_matches(args.boards, a, b, args.seed, lib, args.workers):
        report.add(m)
        if args.progress:
            print(f"\r{m.board}/{args.boards}", end="", file=sys.stderr, flush=True)
    if args.progress:
        print(file=sys.stderr)
    print(json.dumps(report.to_json(), indent=2) if args.json else report.summary())
    return 0
