"""Conformance cases: fixed turns, and what a strategy must do at each.

A case is a view, a seed, and what the strategy then does with a generator
built from that seed: the rule that decides, the candidates it names, the
number it gives each when it judges them, and the card it plays. Any runtime
that loads the compiled strategy must reproduce every case, which is how
runtimes in different languages are held to the same behaviour.

The turns come from random deals played out at random to random points, so
they cover many situations without depending on the strategy under test.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import TypedDict

from bridgetypes.cards import DECK, Card
from bridgetypes.contract import Contract
from bridgetypes.deal import Deal, deal_board, random_deal
from bridgetypes.rng import Rng
from bridgetypes.seats import Seat
from bridgetypes.suits import Strain
from playc.core.engine import Table, View, ViewJson
from playc.export.strategy import FORMAT
from playc.runtime.bot import Bot

#: Values are compared to this tolerance, for runtimes whose float arithmetic
#: rounds differently.
TOLERANCE = 1e-9


class CaseJson(TypedDict):
    #: `View.to_json`.
    view: ViewJson
    seed: int
    at: str
    candidates: list[str]
    values: dict[str, float]
    card: str


class ConformanceJson(TypedDict):
    """`conformance.json`."""

    format: int
    strategy: str
    cases: list[CaseJson]


class BoardJson(TypedDict):
    seed: int
    dealer: str
    hands: dict[str, list[str]]


class BoardsJson(TypedDict):
    """`boards.json`."""

    boards: list[BoardJson]


@dataclass(frozen=True, slots=True)
class Case:
    """A turn, the seed of the generator the strategy is handed there, and
    what it then does."""

    view: View
    seed: int
    #: The rule that decides, as `file:line`.
    at: str
    candidates: tuple[Card, ...]
    values: dict[Card, float]
    card: Card

    def to_json(self) -> CaseJson:
        return {
            "view": self.view.to_json(),
            "seed": self.seed,
            "at": self.at,
            "candidates": list(self.candidates),
            "values": {c: v for c, v in self.values.items()},
            "card": self.card,
        }

    @classmethod
    def from_json(cls, d: CaseJson) -> Case:
        return cls(
            View.from_json(d["view"]),
            d["seed"],
            d["at"],
            tuple(Card(c) for c in d["candidates"]),
            {Card(c): v for c, v in d["values"].items()},
            Card(d["card"]),
        )


@dataclass(frozen=True, slots=True)
class Board:
    """The dealer and hands `deal_board` deals from a seed."""

    seed: int
    dealer: Seat
    hands: Deal

    @classmethod
    def dealt(cls, seed: int) -> Board:
        dealer, hands = deal_board(seed)
        return cls(seed, dealer, hands)

    def to_json(self) -> BoardJson:
        return {
            "seed": self.seed,
            "dealer": self.dealer,
            "hands": {s: list(h) for s, h in self.hands.items()},
        }

    @classmethod
    def from_json(cls, d: BoardJson) -> Board:
        hands = {Seat(s): tuple(Card(c) for c in h) for s, h in d["hands"].items()}
        return cls(d["seed"], Seat(d["dealer"]), hands)


def generate(bot: Bot, *, deals: int = 4, per_deal: int = 4, seed: int = 1) -> ConformanceJson:
    rng = Rng(seed)
    cases: list[CaseJson] = []
    for _ in range(deals):
        strain = tuple(Strain)[rng.below(len(Strain))]
        contract = Contract(1 + rng.below(7), strain, tuple(Seat)[rng.below(len(Seat))])
        table = Table(random_deal(rng), contract)
        for turn in sorted(rng.below(len(DECK)) for _ in range(per_deal)):
            while len(table.plays) < turn:
                table.apply(rng.choice(table.legal()))
            view = table.view(table.player, bot.visibility)
            case_seed = rng.next_u64()
            d = bot.choose(view, Rng(case_seed))
            cases.append(Case(view, case_seed, d.at, d.candidates, d.values, d.card).to_json())
    return {"format": FORMAT, "strategy": bot.id, "cases": cases}


def verify(bot: Bot, conformance: ConformanceJson) -> list[str]:
    """Every way this runtime departs from the cases; empty when it conforms."""
    problems: list[str] = []
    for i, case in enumerate(Case.from_json(c) for c in conformance["cases"]):
        decision = bot.choose(case.view, Rng(case.seed))
        expected = case.values
        if decision.at != case.at:
            problems.append(f"case {i}: rule {decision.at}, expected {case.at}")
        elif decision.candidates != case.candidates:
            problems.append(
                f"case {i}: candidates {decision.candidates}, expected {case.candidates}"
            )
        elif set(decision.values) != set(expected) or any(
            abs(decision.values[c] - v) > TOLERANCE for c, v in expected.items()
        ):
            problems.append(f"case {i}: values {decision.values}, expected {expected}")
        elif decision.card != case.card:
            problems.append(f"case {i}: chose {decision.card}, expected {case.card}")
    return problems


#: Seeds whose boards every runtime must deal alike: the edges of the 32-bit
#: range, and a spread between.
BOARD_SEEDS = [0, 1, 2, 3, 42, 2**31 - 1, 2**31, 2**32 - 1] + [
    Rng(7).below(2**32) for _ in range(16)
]


def board_cases() -> BoardsJson:
    """`deal_board` for each of `BOARD_SEEDS`, as `boards.json` holds it."""
    return {"boards": [Board.dealt(seed).to_json() for seed in BOARD_SEEDS]}


def verify_boards(boards: BoardsJson) -> list[str]:
    """Every board this runtime deals differently; empty when it conforms."""
    return [
        f"board {case['seed']}: dealt differently"
        for case in boards["boards"]
        if Board.from_json(case) != Board.dealt(case["seed"])
    ]
