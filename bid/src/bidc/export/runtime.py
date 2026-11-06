"""The TypeScript bidding runtime, and the conformance cases that hold it to
Python.

`ts/runtime.ts` is the TypeScript twin of what a website needs to bid by an
export: a hand's facts and valuations, whether it meets a `when`, the laws of
the auction, the contract an auction reaches, and the result of a contract.
`write` copies it into a directory and writes `conformance.json` beside it:
the answers Python gives on seeded hands, `when`s and auctions.
`ts/conform.ts` checks the TypeScript against those answers, and `verify`
checks Python.

    write(Path("out/ts"))  →  out/ts/runtime.ts, out/ts/conformance.json
    node bidc/export/ts/conform.ts out/ts   →  PASS  bid runtime (ts): 0 mismatch(es)

The file holds four kinds of case:

  * hands: thirteen cards, and every fact and valuation Python measures on them
  * whens: a `when`, and which of the hands meet it (`"1"` or `"0"` per hand)
  * auctions: a dealer and calls, and after each prefix who calls, whether the
    auction is over, the legal calls and the standing contract
  * results: a level, the tricks declarer took, and the result text
"""

from __future__ import annotations

import json
import random
from collections.abc import Iterable, Sequence
from pathlib import Path
from typing import TypedDict

from bidc.bidding.choose import Hand
from bidc.core.hands.constraints.constraint import Constraint
from bidc.core.hands.honours import Ak, SideAk, Top
from bidc.core.lang.expr import Env, parse_constraint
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

#: Constraints as a rule writes them, one or more for every metric a `when`
#: holds, with choices that factor into `anyOf` and `allOf`.
CONSTRAINTS = (
    "hcp 15-17, short 2+, doubletons 0-1",
    "hcp 12+",
    "hcp <=5",
    "tp 13-21",
    "tp 22+ | hcp 20-21, short 2+",
    "sp(H) 10-12, H 3+",
    "sp(S) 6-9, S 4+",
    "sp(C) 13+, C 3-4",
    "r20 20+, hcp 10-11",
    "hcp 13-21 | hcp 11-12, r20 20+",
    "S 5+, H <=4",
    "H 6, hcp 5-10",
    "C 0-1 | D 0-1",
    "short 0",
    "short 1-2, doubletons 2+",
    "S>H",
    "D>=C, D 3+",
    "H<=S, S 4-5",
    "aces 0 | aces 3+",
    "aces 2, kings 1-2",
    "top H 2+",
    "top S 3, ak C 1+",
    "ak D 2 | ak H 2",
    "side-ak(S) 2+, S 5+",
    "side-ak(D) 0",
    "(hcp 12+ | S 6+), (H 4+ | D 4+)",
    "(hcp 8-10, S 3+) | (hcp 11-12, H 3+) | (tp 13+, C 5+)",
    'hcp 6-9, note "denies four spades"',
)

#: `when`s as an export can write them that a single constraint's factoring
#: does not: an `allOf` beside an `anyOf`, nested choices, every key at once.
WHENS: tuple[When, ...] = (
    {},
    {"notes": ["any hand"]},
    {"allOf": [{"anyOf": [{"hcp": {"min": 12}}, {"length": {"S": {"min": 6}}}]},
               {"anyOf": [{"length": {"H": {"min": 4}}}, {"length": {"D": {"min": 4}}}]}]},
    {"hcp": {"min": 6}, "anyOf": [{"anyOf": [{"aces": {"max": 0}}, {"kings": {"min": 2}}]},
                                  {"allOf": [{"top": {"C": {"min": 1}}}]}]},
    {"hcp": {"min": 4, "max": 30}, "totalPoints": {"min": 5}, "supportPoints": {"trump": "D", "max": 30},
     "ruleOf20": {"min": 12}, "length": {"C": {"max": 7}, "S": {"min": 1}},
     "shortness": {"max": 3}, "doubletons": {"max": 3}, "aces": {"max": 3}, "kings": {"max": 3},
     "top": {"H": {"max": 2}}, "ak": {"S": {"max": 1}}, "sideAk": {"trump": "C", "max": 6},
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
    """Every fact and valuation of a hand, measured by bidc."""
    hand = Hand.of(Card(c) for c in cards)
    hc, placement = hand.klass, hand.placement
    return FactsJson(
        cards=list(cards),
        hcp=hc.hcp,
        length={s: hc.length(s) for s in Suit},
        aces=hc.aces,
        kings=hc.kings,
        top={s: Top(s).count(placement) for s in Suit},
        ak={s: Ak(s).count(placement) for s in Suit},
        shortest=hc.shortest,
        doubletons=hc.doubletons,
        lengthPoints=hc.length_points(),
        totalPoints=hc.total_points(),
        ruleOf20=hc.rule_of_20(),
        shortSuitPoints={s: hc.short_suit_points(s) for s in Suit},
        supportPoints={s: hc.support_points(s) for s in Suit},
        sideAk={s: SideAk(s).count(placement) for s in Suit},
    )


def matches(hands: Sequence[Sequence[str]], when: When) -> str:
    """Which of `hands` meet `when`: `1` or `0` for each."""
    need = Constraint.from_json(when)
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
    any `extra` ones (such as every `when` a system exports)."""
    rng = random.Random(seed)
    hands = [c.split() for c in EDGE_HANDS] + _random_hands(rng, deals)
    whens: list[When] = [parse_constraint(t, Env({})).to_json() for t in CONSTRAINTS]
    seen: set[str] = set()
    when_cases: list[WhenCaseJson] = []
    for w in [*whens, *WHENS, *extra]:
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
        "// Copied by bidc from bid/src/bidc/export/ts/runtime.ts. Do not edit: change\n"
        "// it there and run `bidc runtime`.\n\n" + RUNTIME.read_text()
    )
    data = out / CASES
    data.write_text(json.dumps(cases(seed, extra), indent=1) + "\n")
    return [runtime, data]
