"""`bridgesim` — the command line. Each command is described by its argparse help."""

from __future__ import annotations

import argparse
import json
import sys
from dataclasses import replace
from pathlib import Path

from . import corpus
from .hand import run_batch
from .library import DEFAULT_OUT, Library, Lineup, Team
from .match import Report, TeamStats, run_matches


def team(text: str) -> Team:
    """`system/strategy`, or a system alone for a team that plays double dummy
    or only bids."""
    system, sep, strategy = text.partition("/")
    if not system or (sep and not strategy):
        raise argparse.ArgumentTypeError(f"a team is system/strategy, e.g. sayc/basic: {text!r}")
    return Team(system, strategy or None)


def cmd_batch(args) -> int:
    lib = Library(args.out)
    dd = set(args.double_dummy)
    lineup = Lineup(_dd(args.ns, "ns" in dd), _dd(args.ew, "ew" in dd))
    for r in run_batch(args.boards, lineup, args.seed, lib, args.workers):
        if args.json:
            print(json.dumps(r.to_json()))
            continue
        made = "" if r.play is None else f"{r.play.result:+d}".replace("+0", "=")
        contract = "passed out" if r.contract is None else f"{r.contract} {made}"
        print(f"{r.board:4}  {contract:<16} {r.score:+6d}  {r.bidding}")
    return 0


def cmd_compare(args) -> int:
    lib = Library(args.out)
    dd = set(args.double_dummy)
    a, b = _dd(args.a, "a" in dd), _dd(args.b, "b" in dd)
    report = Report(TeamStats(a), TeamStats(b))
    for m in run_matches(args.boards, a, b, args.seed, lib, args.workers):
        report.add(m)
        if args.progress:
            print(f"\r{m.board}/{args.boards}", end="", file=sys.stderr, flush=True)
    if args.progress:
        print(file=sys.stderr)
    print(json.dumps(report.to_json(), indent=2) if args.json else report.summary())
    return 0


def _dd(t: Team, double_dummy: bool) -> Team:
    if double_dummy and t.strategy:
        raise argparse.ArgumentTypeError(f"{t} plays by a strategy, so it cannot be double dummy")
    return replace(t, double_dummy=double_dummy)


DD = "this team sees every card and plays perfectly (name it by its system alone); repeatable"


def cmd_corpus(args) -> int:
    def progress(done: int, total: int) -> None:
        print(f"\r{done}/{total} boards solved", end="", file=sys.stderr, flush=True)

    added = corpus.build(args.boards, args.seed, args.first, args.path, progress)
    if added:
        print(file=sys.stderr)
    with corpus.Corpus(args.path) as c:
        print(f"added {added} board(s); {args.path} holds {len(c)}")
    return 0


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="bridgesim", description=__doc__)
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

    k = sub.add_parser("corpus", help="add deals and their double-dummy tables to the corpus")
    k.add_argument("--boards", type=int, default=10000)
    k.add_argument("--seed", type=int, default=1)
    k.add_argument("--first", type=int, default=1, help="the first board to add")
    k.add_argument("--path", type=Path, default=corpus.DEFAULT_PATH)
    k.set_defaults(fn=cmd_corpus)

    args = ap.parse_args(argv)
    try:
        return args.fn(args)
    except (FileNotFoundError, argparse.ArgumentTypeError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
