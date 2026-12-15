"""The TypeScript bidding runtime, and the conformance cases that hold it to
this reader.

`ts/runtime.ts` is the TypeScript twin of what a website needs to bid by an
export: a hand's facts and valuations, whether it meets a `when`, the laws of
the auction, the contract an auction reaches, and the result of a contract.
`write` copies it into a directory and writes `conformance.json` beside it:
the answers this reader gives on seeded hands, `when`s and auctions.
`ts/conform.ts` checks the TypeScript against those answers, and `verify`
checks the reader.

    python -m bidreader.runtime --out out/ts           →  runtime.ts, conformance.json
    python -m bidreader.runtime --out out/ts --check   →  PASS lines for Python and TypeScript

The file holds four kinds of case:

  * hands: thirteen cards, and every fact and valuation Python measures on them
  * whens: a `when`, and which of the hands meet it (`"1"` or `"0"` per hand)
  * auctions: a dealer and calls, and after each prefix who calls, whether the
    auction is over, the legal calls and the standing contract
  * results: a level, the tricks declarer took, and the result text
"""

from __future__ import annotations

import argparse
import json
import random
import shutil
import subprocess
import sys
from collections.abc import Iterable, Sequence
from pathlib import Path
from typing import TypedDict

from bidreader.choose import Hand
from bidreader.when import read
from bridgetypes.auction import Auction
from bridgetypes.calls import PASS, Call, Double, Pass, Redouble, parse_call
from bridgetypes.cards import DECK, Card
from bridgetypes.contract import Contract, ContractJson, result
from bridgetypes.deck import HAND_SIZE
from bridgetypes.seats import Seat
from bridgetypes.suits import Strain, Suit
from bridgetypes.when import When

TS = Path(__file__).resolve().parent / "ts"
#: The runtime, copied into the consumer's directory.
RUNTIME = TS / "runtime.ts"
#: The TypeScript conformance runner: `node conform.ts <dir>`.
CONFORM = TS / "conform.ts"
CASES = "conformance.json"

#: The `when` the compiler writes for a constraint as a rule writes it, the
#: constraint above each: one or more for every metric a `when` holds, with
#: choices that factor into `anyOf` and `allOf`.
CONSTRAINT_WHENS: tuple[When, ...] = (
    # hcp 15-17, short 2+, doubletons 0-1
    {"hcp": {"min": 15, "max": 17}, "shortness": {"min": 2}, "doubletons": {"min": 0, "max": 1}},
    # hcp 12+
    {"hcp": {"min": 12}},
    # hcp <=5
    {"hcp": {"max": 5}},
    # tp 13-21
    {"totalPoints": {"min": 13, "max": 21}},
    # tp 22+ | hcp 20-21, short 2+
    {"anyOf": [{"totalPoints": {"min": 22}}, {"hcp": {"min": 20, "max": 21}, "shortness": {"min": 2}}]},
    # sp(H) 10-12, H 3+
    {"supportPoints": {"trump": "H", "min": 10, "max": 12}, "length": {"H": {"min": 3}}},
    # sp(S) 6-9, S 4+
    {"supportPoints": {"trump": "S", "min": 6, "max": 9}, "length": {"S": {"min": 4}}},
    # sp(C) 13+, C 3-4
    {"supportPoints": {"trump": "C", "min": 13}, "length": {"C": {"min": 3, "max": 4}}},
    # r20 20+, hcp 10-11
    {"hcp": {"min": 10, "max": 11}, "ruleOf20": {"min": 20}},
    # hcp 13-21 | hcp 11-12, r20 20+
    {"anyOf": [{"hcp": {"min": 13, "max": 21}}, {"hcp": {"min": 11, "max": 12}, "ruleOf20": {"min": 20}}]},
    # S 5+, H <=4
    {"length": {"H": {"max": 4}, "S": {"min": 5}}},
    # H 6, hcp 5-10
    {"hcp": {"min": 5, "max": 10}, "length": {"H": {"min": 6, "max": 6}}},
    # C 0-1 | D 0-1
    {"anyOf": [{"length": {"C": {"min": 0, "max": 1}}}, {"length": {"D": {"min": 0, "max": 1}}}]},
    # short 0
    {"shortness": {"min": 0, "max": 0}},
    # short 1-2, doubletons 2+
    {"shortness": {"min": 1, "max": 2}, "doubletons": {"min": 2}},
    # S>H
    {"longer": [{"longer": "S", "shorter": "H"}]},
    # D>=C, D 3+
    {"length": {"D": {"min": 3}}, "longer": [{"longer": "D", "shorter": "C", "orEqual": True}]},
    # H<=S, S 4-5
    {"length": {"S": {"min": 4, "max": 5}}, "longer": [{"longer": "S", "shorter": "H", "orEqual": True}]},
    # aces 0 | aces 3+
    {"anyOf": [{"aces": {"min": 0, "max": 0}}, {"aces": {"min": 3}}]},
    # aces 2, kings 1-2
    {"aces": {"min": 2, "max": 2}, "kings": {"min": 1, "max": 2}},
    # top H 2+
    {"top": {"H": {"min": 2}}},
    # top S 3, ak C 1+
    {"top": {"S": {"min": 3, "max": 3}}, "ak": {"C": {"min": 1}}},
    # ak D 2 | ak H 2
    {"anyOf": [{"ak": {"D": {"min": 2, "max": 2}}}, {"ak": {"H": {"min": 2, "max": 2}}}]},
    # side-ak(S) 2+, S 5+
    {"length": {"S": {"min": 5}}, "sideAk": {"trump": "S", "min": 2}},
    # side-ak(D) 0
    {"sideAk": {"trump": "D", "min": 0, "max": 0}},
    # (hcp 12+ | S 6+), (H 4+ | D 4+)
    {"allOf": [{"anyOf": [{"hcp": {"min": 12}}, {"length": {"S": {"min": 6}}}]}, {"anyOf": [{"length": {"H": {"min": 4}}}, {"length": {"D": {"min": 4}}}]}]},
    # (hcp 8-10, S 3+) | (hcp 11-12, H 3+) | (tp 13+, C 5+)
    {"anyOf": [{"hcp": {"min": 8, "max": 10}, "length": {"S": {"min": 3}}}, {"hcp": {"min": 11, "max": 12}, "length": {"H": {"min": 3}}}, {"totalPoints": {"min": 13}, "length": {"C": {"min": 5}}}]},
    # hcp 6-9, note "denies four spades"
    {"hcp": {"min": 6, "max": 9}, "notes": ["denies four spades"]},
)  # fmt: skip

#: `when`s as the compiler can write them that a single constraint's factoring
#: does not: an `allOf` beside an `anyOf`, nested choices, every key at once.
WHENS: tuple[When, ...] = (
    {},
    {"notes": ["any hand"]},
    {"qj": {"min": 3, "max": 5}},
    {"allOf": [{"anyOf": [{"hcp": {"min": 12}}, {"length": {"S": {"min": 6}}}]},
               {"anyOf": [{"length": {"H": {"min": 4}}}, {"length": {"D": {"min": 4}}}]}]},
    {"hcp": {"min": 6}, "anyOf": [{"anyOf": [{"aces": {"max": 0}}, {"kings": {"min": 2}}]},
                                  {"allOf": [{"top": {"C": {"min": 1}}}]}]},
    {"hcp": {"min": 4, "max": 30}, "totalPoints": {"min": 5}, "supportPoints": {"trump": "D", "max": 30},
     "ruleOf20": {"min": 12}, "length": {"C": {"max": 7}, "S": {"min": 1}},
     "shortness": {"max": 3}, "doubletons": {"max": 3}, "aces": {"max": 3}, "kings": {"max": 3},
     "qj": {"max": 9}, "top": {"H": {"max": 2}}, "ak": {"S": {"max": 1}}, "sideAk": {"trump": "C", "max": 6},
     "longer": [{"longer": "S", "shorter": "C", "orEqual": True}]},
)  # fmt: skip

#: Hands at the edges of the valuations: voids, long suits, every honour.
EDGE_HANDS = (
    "SA SK SQ SJ ST S9 S8 HA HK HQ HJ HT H9",
    "SA SK SQ SJ ST S9 S8 S7 S6 S5 S4 S3 S2",
    "S2 S3 S4 H2 H3 H4 D2 D3 D4 C2 C3 C4 C5",
    "SA HA DA CA SK HK DK CK SQ HQ DQ CQ SJ",
    "SA SK SQ SJ S2 HA HK HQ HJ H2 DA DK D2",
    "S2 S3 S4 S5 S6 H2 H3 H4 H5 H6 D2 D3 C2",
    "SA S2 S3 HA H2 H3 DA D2 D3 CA C2 C3 C4",
)

#: Auctions whose cases a random walk is unlikely to reach.
EDGE_AUCTIONS = (
    ("N", ""),
    ("N", "P/P/P/P"),
    ("E", "P/P/P/1C/P/P/P"),
    ("S", "1C/X/XX/P/P/P"),
    ("W", "1S/P/2S/X/P/P/XX/P/P/P"),
    ("N", "1H/P/2C/P/2H/P/4H/X/P/P/P"),
    ("E", "1N/X/P/P/2C/P/P/X/XX/2D/P/P/P"),
    ("S", "1D/1S/2S/P/3N/P/P/P"),
    ("N", "7N/X/XX/P/P/P"),
)


class FactsJson(TypedDict):
    """A hand and every fact the runtime measures on it."""

    cards: list[str]
    hcp: int
    length: dict[str, int]
    aces: int
    kings: int
    top: dict[str, int]
    ak: dict[str, int]
    shortest: int
    doubletons: int
    lengthPoints: int
    totalPoints: int
    ruleOf20: int
    shortSuitPoints: dict[str, int]
    supportPoints: dict[str, int]
    sideAk: dict[str, int]


class WhenCaseJson(TypedDict):
    when: When
    #: One character per hand, in order: `1` when it meets `when`.
    matches: str


class StepJson(TypedDict):
    """The auction after its first `calls` calls."""

    calls: int
    seat: str
    finished: bool
    legal: list[str]
    contract: ContractJson | None


class AuctionCaseJson(TypedDict):
    dealer: str
    calls: list[str]
    steps: list[StepJson]


class ResultCaseJson(TypedDict):
    level: int
    tricks: int
    text: str


class CasesJson(TypedDict):
    seed: int
    hands: list[FactsJson]
    whens: list[WhenCaseJson]
    auctions: list[AuctionCaseJson]
    results: list[ResultCaseJson]


# --- what Python says -----------------------------------------------------------


def facts(cards: Sequence[str]) -> FactsJson:
    """Every fact and valuation of a hand, measured in Python."""
    f = Hand.of(Card(c) for c in cards).facts
    return FactsJson(
        cards=list(cards),
        hcp=f.hcp,
        length={s: f.length.of(s) for s in Suit},
        aces=f.aces,
        kings=f.kings,
        top={s: f.top.of(s) for s in Suit},
        ak={s: f.ak.of(s) for s in Suit},
        shortest=f.shortest,
        doubletons=f.doubletons,
        lengthPoints=f.length_points,
        totalPoints=f.total_points,
        ruleOf20=f.rule_of_20,
        shortSuitPoints={s: f.short_suit_points(s) for s in Suit},
        supportPoints={s: f.support_points(s) for s in Suit},
        sideAk={s: f.side_ak(s) for s in Suit},
    )


def matches(hands: Sequence[Sequence[str]], when: When) -> str:
    """Which of `hands` meet `when`: `1` or `0` for each."""
    need = read(when)
    return "".join("1" if Hand.of(Card(c) for c in h).meets(need) else "0" for h in hands)


def steps(dealer: Seat, calls: Sequence[Call]) -> list[StepJson]:
    """The auction after each prefix of `calls`, the empty one first."""
    out: list[StepJson] = []
    for n in range(len(calls) + 1):
        a = Auction(tuple(calls[:n]), dealer)
        contract = a.contract
        out.append(
            StepJson(
                calls=n,
                seat=a.seat,
                finished=a.finished,
                legal=[c.segment for c in a.legal_calls()],
                contract=None if contract is None else contract.to_json(),
            )
        )
    return out


def results() -> list[ResultCaseJson]:
    out: list[ResultCaseJson] = []
    for level in range(1, 8):
        contract = Contract(level, Strain.NOTRUMP, Seat.NORTH)
        for tricks in range(14):
            out.append(ResultCaseJson(level=level, tricks=tricks, text=result(contract, tricks)))
    return out


# --- making the cases ------------------------------------------------------------


def _random_hands(rng: random.Random, deals: int) -> list[list[str]]:
    hands: list[list[str]] = []
    for _ in range(deals):
        deck: list[str] = list(DECK)
        rng.shuffle(deck)
        hands += [sorted(deck[i : i + HAND_SIZE]) for i in range(0, len(deck), HAND_SIZE)]
    return hands


def _random_auction(rng: random.Random) -> tuple[Seat, list[Call]]:
    """A legal auction to its end: mostly passes and low bids, with doubles and
    redoubles whenever they are legal half the time."""
    a = Auction(dealer=rng.choice(list(Seat)))
    calls: list[Call] = []
    while not a.finished:
        legal = a.legal_calls()
        doubles = [c for c in legal if isinstance(c, (Double, Redouble))]
        bids = [c for c in legal if not isinstance(c, (Pass, Double, Redouble))]
        roll = rng.random()
        if doubles and roll < 0.25:
            call = rng.choice(doubles)
        elif bids and roll < 0.6:
            call = bids[min(int(rng.expovariate(0.5)), len(bids) - 1)]
        else:
            call = PASS
        calls.append(call)
        a = a.then(call)
    return a.dealer, calls


def cases(
    seed: int = 1, extra: Iterable[When] = (), deals: int = 25, auctions: int = 60
) -> CasesJson:
    """The conformance cases: seeded hands and auctions, the built-in `when`s and
    any `extra` ones (such as every `when` in a system's tree)."""
    rng = random.Random(seed)
    hands = [c.split() for c in EDGE_HANDS] + _random_hands(rng, deals)
    seen: set[str] = set()
    when_cases: list[WhenCaseJson] = []
    for w in [*CONSTRAINT_WHENS, *WHENS, *extra]:
        key = json.dumps(w, sort_keys=True)
        if key not in seen:
            seen.add(key)
            when_cases.append(WhenCaseJson(when=w, matches=matches(hands, w)))
    walks: list[tuple[Seat, list[Call]]] = [
        (Seat(d), [parse_call(s) for s in p.split("/")] if p else []) for d, p in EDGE_AUCTIONS
    ]
    walks += [_random_auction(rng) for _ in range(auctions)]
    return CasesJson(
        seed=seed,
        hands=[facts(h) for h in hands],
        whens=when_cases,
        auctions=[
            AuctionCaseJson(dealer=d, calls=[c.segment for c in cs], steps=steps(d, cs))
            for d, cs in walks
        ],
        results=results(),
    )


def verify(data: CasesJson) -> list[str]:
    """Where Python disagrees with `data`: one line per mismatch."""
    problems: list[str] = []
    for i, h in enumerate(data["hands"]):
        if (got := facts(h["cards"])) != h:
            problems.append(f"hand {i}: {got}, expected {h}")
    hands = [h["cards"] for h in data["hands"]]
    for i, w in enumerate(data["whens"]):
        if (got := matches(hands, w["when"])) != w["matches"]:
            problems.append(f"when {i} {json.dumps(w['when'])}: {got}, expected {w['matches']}")
    for a in data["auctions"]:
        calls = [parse_call(s) for s in a["calls"]]
        if (got := steps(Seat(a["dealer"]), calls)) != a["steps"]:
            problems.append(f"auction {a['dealer']} {'/'.join(a['calls'])}: differs")
    if results() != data["results"]:
        problems.append("results differ")
    return problems


def write(out: Path, seed: int = 1, extra: Iterable[When] = ()) -> list[Path]:
    """Write `out/runtime.ts` and `out/conformance.json`."""
    out.mkdir(parents=True, exist_ok=True)
    runtime = out / RUNTIME.name
    runtime.write_text(
        "// Copied from bid/reader/src/bidreader/ts/runtime.ts. Do not edit: change\n"
        "// it there and run `python -m bidreader.runtime`.\n\n" + RUNTIME.read_text()
    )
    data = out / CASES
    data.write_text(json.dumps(cases(seed, extra), indent=1) + "\n")
    return [runtime, data]


def main(argv: Sequence[str] | None = None) -> int:
    """Write the runtime and its cases into `--out`, or `--check` both runtimes
    against the cases there."""
    ap = argparse.ArgumentParser(
        prog="python -m bidreader.runtime",
        description="write the TypeScript bidding runtime and its conformance cases, or --check them",
    )
    ap.add_argument("--out", type=Path, required=True, help="directory for runtime.ts")
    ap.add_argument("--seed", type=int, default=1, help="seed for the conformance cases")
    ap.add_argument(
        "--check",
        action="store_true",
        help="check Python and TypeScript against the cases in --out",
    )
    args = ap.parse_args(argv)
    if not args.check:
        written = write(args.out, seed=args.seed)
        print(f"wrote {args.out}/: {', '.join(p.name for p in written)}")
        return 0
    path = args.out / CASES
    if not path.is_file():
        print(f"FAIL  no {path}; run `python -m bidreader.runtime --out {args.out}` first")
        return 1
    problems = verify(json.loads(path.read_text()))
    for p in problems[:20]:
        print(f"  {p}")
    print(f"{'FAIL' if problems else 'PASS'}  bid runtime (py): {len(problems)} mismatch(es)")
    code = 1 if problems else 0
    node = shutil.which("node")
    if node is None:
        print("FAIL  ts: node is not on PATH (22.18+ runs the .ts modules directly)")
        return 1
    sys.stdout.flush()
    done = subprocess.run([node, str(CONFORM), str(args.out)], check=False)
    return code | (1 if done.returncode else 0)


if __name__ == "__main__":
    raise SystemExit(main())
