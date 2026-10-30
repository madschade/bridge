"""`model` — the command line. Each command is described by its argparse help."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from bridgesim.corpus import DEFAULT_PATH, Corpus
from bridgesim.library import DEFAULT_OUT, Library

from .bidding import Models, table_bid
from .config import RunConfig
from .measure import Summary, measure
from .seats import Table
from .train import train


def _progress(text: str) -> None:
    print(f"\r{text}", end="", file=sys.stderr, flush=True)


def _table(seats: list[str]) -> Table:
    """One system for all four seats, or each seat as `N=...`."""
    if len(seats) == 1 and "=" not in seats[0]:
        return Table.parse(*[f"system:{seats[0]}"] * 4)
    given = dict(s.split("=", 1) for s in seats if "=" in s)
    if len(seats) != 4 or sorted(given) != sorted("NESW"):
        raise ValueError("name one system, or every seat: N=... E=... S=... W=...")
    table = Table.parse(given["N"], given["E"], given["S"], given["W"])
    if any(s.kind == "learner" for s in table.seats):
        raise ValueError(
            "a learner only plays while training; measure its saved weights with frozen:"
        )
    return table


def cmd_train(args) -> int:
    config = RunConfig.load(args.config)
    run = train(
        config,
        args.config.read_text(),
        Library(args.out),
        args.resume,
        say=lambda text: print(text, flush=True),
    )
    print(f"done: {run}")
    return 0


def cmd_measure(args) -> int:
    table = _table(args.seats)
    bid = table_bid(table, Models(Library(args.out)))
    print(table, file=sys.stderr)
    summary = Summary()
    out = args.jsonl.open("w") if args.jsonl else None
    try:
        with Corpus(args.corpus) as corpus:
            total = args.boards or len(corpus) - args.first + 1
            for r in measure(bid, corpus, args.boards, args.first, args.seed):
                summary.add(r)
                if out:
                    out.write(json.dumps(r.to_json()) + "\n")
                if summary.boards % 1000 == 0:
                    _progress(f"{summary.boards}/{total}")
    finally:
        if out:
            out.close()
    _progress(f"{summary.boards}/{total}\n")
    print(summary.text())
    return 0


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="model", description=__doc__)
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
