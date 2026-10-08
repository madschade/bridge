"""`bridgesim` — the command line. Each command is described by its argparse help."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from .hand import run_batch
from .library import DEFAULT_OUT, Library, Lineup, Team
from .match import Report, TeamStats, run_matches


def team(text: str) -> Team:
    system, sep, strategy = text.partition("/")
    if not sep or not system or not strategy:
        raise argparse.ArgumentTypeError(f"a team is system/strategy, e.g. sayc/basic: {text!r}")
    return Team(system, strategy)


def cmd_batch(args) -> int:
    lib = Library(args.out)
    for r in run_batch(args.boards, Lineup(args.ns, args.ew), args.seed, lib):
        if args.json:
            print(json.dumps(r.to_json()))
            continue
        made = "" if r.play is None else f"{r.play.result:+d}".replace("+0", "=")
        contract = "passed out" if r.contract is None else f"{r.contract} {made}"
        print(f"{r.board:4}  {contract:<16} {r.score:+6d}  {r.bidding}")
    return 0


def cmd_compare(args) -> int:
    lib = Library(args.out)
    report = Report(TeamStats(args.a), TeamStats(args.b))
    for m in run_matches(args.boards, args.a, args.b, args.seed, lib):
        report.add(m)
        if args.progress:
            print(f"\r{m.board}/{args.boards}", end="", file=sys.stderr, flush=True)
    if args.progress:
        print(file=sys.stderr)
    print(json.dumps(report.to_json(), indent=2) if args.json else report.summary())
    return 0


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="bridgesim", description=__doc__)
    ap.add_argument("--out", type=Path, default=DEFAULT_OUT, help="where `just prepare` wrote")
    sub = ap.add_subparsers(dest="cmd", required=True)

    b = sub.add_parser("batch", help="bid, play and score random deals, one line each")
    b.add_argument("ns", type=team, help="North-South as system/strategy")
    b.add_argument("ew", type=team, help="East-West as system/strategy")
    b.add_argument("--boards", type=int, default=10)
    b.add_argument("--seed", type=int, default=1)
    b.add_argument("--json", action="store_true", help="one JSON result per line")
    b.set_defaults(fn=cmd_batch)

    c = sub.add_parser("compare", help="a duplicate match between two teams")
    c.add_argument("a", type=team, help="team A as system/strategy")
    c.add_argument("b", type=team, help="team B as system/strategy")
    c.add_argument("--boards", type=int, default=100)
    c.add_argument("--seed", type=int, default=1)
    c.add_argument("--json", action="store_true", help="the report as JSON")
    c.add_argument("--progress", action="store_true", help="count boards on stderr")
    c.set_defaults(fn=cmd_compare)

    args = ap.parse_args(argv)
    try:
        return args.fn(args)
    except FileNotFoundError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
