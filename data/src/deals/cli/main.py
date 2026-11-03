"""`deals` — the command line. Each command is described by its argparse help,
and lives in the module of its name."""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

from deals.core.corpus import DEFAULT_PATH

from .build import cmd_build


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        prog="deals", description="the deal corpus: deals with their double-dummy tables"
    )
    sub = ap.add_subparsers(dest="cmd", required=True)

    b = sub.add_parser("build", help="add deals and their double-dummy tables to the corpus")
    b.add_argument("--boards", type=int, default=10000)
    b.add_argument("--seed", type=int, default=1)
    b.add_argument("--first", type=int, default=1, help="the first board to add")
    b.add_argument("--path", type=Path, default=DEFAULT_PATH)
    b.set_defaults(fn=cmd_build)

    args = ap.parse_args(argv)
    try:
        return args.fn(args)
    except FileNotFoundError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
