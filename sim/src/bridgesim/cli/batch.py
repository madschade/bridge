"""`bridgesim batch`: bid, play and score random deals, one line each."""

from __future__ import annotations

import json

from bridgesim.core.hand import run_batch
from bridgesim.core.library import Library, Lineup

from .common import double_dummy


def cmd_batch(args) -> int:
    lib = Library(args.out)
    dd = set(args.double_dummy)
    lineup = Lineup(double_dummy(args.ns, "ns" in dd), double_dummy(args.ew, "ew" in dd))
    for r in run_batch(args.boards, lineup, args.seed, lib, args.workers):
        if args.json:
            print(json.dumps(r.to_json()))
            continue
        made = "" if r.play is None else f"{r.play.result:+d}".replace("+0", "=")
        contract = "passed out" if r.contract is None else f"{r.contract} {made}"
        print(f"{r.board:4}  {contract:<16} {r.score:+6d}  {r.bidding}")
    return 0
