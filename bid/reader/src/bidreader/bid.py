"""`python -m bidreader.bid <folder> <id>`: a compiled system bidding as
`bidc bid` runs, for checking one against the other.

In: the folder `bidc emit --python-out` wrote and a system's id; on standard input one case a line, an auction
(`1H/P/1S`, `-` for the opening position), a tab, and a hand as thirteen
two-letter cards, suit first (`SA HT C2 …`). Out: a line a case, the call and
whether the system has one (`1S true`, `P false`); a bad line goes to standard
error and the exit code is 1.
"""

from __future__ import annotations

import sys
from pathlib import Path

from bridgetypes.calls import Call, parse_call
from bridgetypes.cards import Card

from .bidder import System, load_emitted

#: Exit codes: a bad case, and a bad command line.
BAD_CASE = 1
USAGE = 2


def segments_of(auction: str) -> list[str]:
    """The segments of an auction as `bidc` reads it: `-` or nothing for the
    opening position, `1H/P/1S` or `1H-P-1S`, `NT` read as `N`
    (`explainSegments`)."""
    text = "" if auction.strip() == "-" else auction.strip()
    return [x for x in text.replace("-", "/").upper().replace("NT", "N").split("/") if x]


def answer(bidder: System, line: str) -> str:
    """The output line for one case."""
    parts = line.split("\t")
    if len(parts) != 2:
        raise ValueError(f"not an auction, a tab and a hand: {line}")
    auction: list[Call] = [parse_call(seg) for seg in segments_of(parts[0])]
    hand = [Card(c) for c in parts[1].split(" ") if c]
    call = bidder.bid(auction, hand)
    return "P false" if call is None else f"{call.segment} true"


def main(argv: list[str]) -> int:
    if len(argv) != 2:
        sys.stderr.write("usage: python -m bidreader.bid <folder> <id> < cases.tsv\n")
        return USAGE
    bidder = load_emitted(Path(argv[0]))[argv[1]].load()
    out: list[str] = []
    code = 0
    for raw in sys.stdin.read().split("\n"):
        line = raw.strip()
        if not line:
            continue
        try:
            out.append(answer(bidder, line))
        except ValueError as e:
            sys.stderr.write(f"bid: error: {e}\n")
            code = BAD_CASE
    sys.stdout.write("".join(f"{x}\n" for x in out))
    return code


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
