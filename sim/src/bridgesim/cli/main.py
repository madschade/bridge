"""`bridgesim` — the command line. Each command is described by its argparse help,
and lives in the module of its name."""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

from bridgesim.core.library import DEFAULT_OUT

from .batch import cmd_batch
from .common import DD, team
from .compare import cmd_compare


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        prog="bridgesim", description="bots bidding and playing deals against each other"
    )
    ap.add_argument("--out", type=Path, default=DEFAULT_OUT, help="where `just prepare` wrote")
    sub = ap.add_subparsers(dest="cmd", required=True)

    b = sub.add_parser("batch", help="bid, play and score random deals, one line each")
    b.add_argument("ns", type=team, help="North-South as system/strategy, or a system alone")
    b.add_argument("ew", type=team, help="East-West as system/strategy, or a system alone")
    b.add_argument("--boards", type=int, default=10)
    b.add_argument("--seed", type=int, default=1)
    b.add_argument("--workers", type=int, default=None, help="processes; one per core by default")
    b.add_argument("--double-dummy", choices=("ns", "ew"), action="append", default=[], help=DD)
    b.add_argument("--json", action="store_true", help="one JSON result per line")
    b.set_defaults(fn=cmd_batch)

    c = sub.add_parser("compare", help="a duplicate match between two teams")
    c.add_argument("a", type=team, help="team A as system/strategy, or a system alone")
    c.add_argument("b", type=team, help="team B as system/strategy, or a system alone")
    c.add_argument("--boards", type=int, default=100)
    c.add_argument("--seed", type=int, default=1)
    c.add_argument("--workers", type=int, default=None, help="processes; one per core by default")
    c.add_argument("--double-dummy", choices=("a", "b"), action="append", default=[], help=DD)
    c.add_argument("--json", action="store_true", help="the report as JSON")
    c.add_argument("--progress", action="store_true", help="count boards on stderr")
    c.set_defaults(fn=cmd_compare)

    args = ap.parse_args(argv)
    try:
        return args.fn(args)
    except (FileNotFoundError, argparse.ArgumentTypeError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
