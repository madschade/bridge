"""`deals build`: add deals and their double-dummy tables to the corpus."""

from __future__ import annotations

import sys

from deals.core import corpus


def cmd_build(args) -> int:
    def progress(done: int, total: int) -> None:
        print(f"\r{done}/{total} boards solved", end="", file=sys.stderr, flush=True)

    added = corpus.build(args.boards, args.seed, args.first, args.path, progress)
    if added:
        print(file=sys.stderr)
    with corpus.Corpus(args.path) as c:
        print(f"added {added} board(s); {args.path} holds {len(c)}")
    return 0
