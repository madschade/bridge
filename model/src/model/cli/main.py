"""`model` — the command line. Each command is described by its argparse help,
and lives in the module of its name."""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

from bridgesim.core.library import DEFAULT_OUT
from deals.core.corpus import DEFAULT_PATH

from .measure import cmd_measure
from .train import cmd_train


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        prog="model", description="bidding models trained and measured on the deal corpus"
    )
    ap.add_argument("--out", type=Path, default=DEFAULT_OUT, help="where `just sim prepare` wrote")
    ap.add_argument("--corpus", type=Path, default=DEFAULT_PATH, help="the deal corpus")
    sub = ap.add_subparsers(dest="cmd", required=True)

    t = sub.add_parser("train", help="train the learners of a run config")
    t.add_argument("config", type=Path, help="the run's config, e.g. configs/selfplay.toml")
    t.add_argument("--resume", action="store_true", help="carry on a run from its latest weights")
    t.set_defaults(fn=cmd_train)

    m = sub.add_parser("measure", help="bid the corpus at a table and score it against par")
    m.add_argument(
        "seats",
        nargs="+",
        help="a system for all four seats, e.g. sayc; or every seat, e.g. "
        "N=frozen:first-run/a/latest E=system:sayc S=frozen:first-run/a/latest W=system:sayc",
    )
    m.add_argument(
        "--boards", type=int, default=None, help="how many; every board from --first by default"
    )
    m.add_argument("--first", type=int, default=1, help="the first board")
    m.add_argument("--seed", type=int, default=1)
    m.add_argument("--jsonl", type=Path, help="also write each board's result here, one per line")
    m.set_defaults(fn=cmd_measure)

    args = ap.parse_args(argv)
    try:
        return args.fn(args)
    except (FileNotFoundError, FileExistsError, ValueError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
