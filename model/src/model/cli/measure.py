"""`model measure`: bid the corpus at a table and score it against par."""

from __future__ import annotations

import json
import sys

from bridgesim.core.library import Library
from bridgetypes.seats import Seat
from deals.core.corpus import Corpus
from model.core.bidding import Models, table_bid
from model.core.measure import Summary, measure
from model.core.seats import Table


def _progress(text: str) -> None:
    print(f"\r{text}", end="", file=sys.stderr, flush=True)


def _table(seats: list[str]) -> Table:
    """One system for all four seats, or each seat as `N=...`."""
    if len(seats) == 1 and "=" not in seats[0]:
        one = f"system:{seats[0]}"
        return Table.parse(one, one, one, one)
    given = dict(s.split("=", 1) for s in seats if "=" in s)
    if len(seats) != len(Seat) or set(given) != set(Seat):
        raise ValueError("name one system, or every seat: N=... E=... S=... W=...")
    n, e, s, w = (given[seat] for seat in Seat)
    table = Table.parse(n, e, s, w)
    if any(s.kind == "learner" for s in table.callers):
        raise ValueError(
            "a learner only plays while training; measure its saved weights with frozen:"
        )
    return table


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
