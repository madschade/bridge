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

from typing import Any

from bridgetypes.cards import DECK
from bridgetypes.seats import Seat
from bridgetypes.suits import Strain
from playc.core.cards import deal_board, random_deal
from playc.core.engine import Contract, Table, View
from playc.core.rng import Rng
from playc.export.strategy import FORMAT
from playc.runtime.bot import Bot

#: Values are compared to this tolerance, for runtimes whose float arithmetic
#: rounds differently.
TOLERANCE = 1e-9


def generate(bot: Bot, *, deals: int = 4, per_deal: int = 4, seed: int = 1) -> dict[str, Any]:
    rng = Rng(seed)
    cases: list[dict[str, Any]] = []
    for _ in range(deals):
        strain = tuple(Strain)[rng.below(len(Strain))]
        contract = Contract(1 + rng.below(7), strain, tuple(Seat)[rng.below(len(Seat))])
        table = Table(random_deal(rng), contract)
        for turn in sorted(rng.below(len(DECK)) for _ in range(per_deal)):
            while len(table.plays) < turn:
                table.apply(rng.choice(table.legal()))
            view = table.view(table.player, bot.visibility)
            case_seed = rng.next_u64()
            decision = bot.choose(view, Rng(case_seed))
            cases.append(
                {
                    "view": view.to_json(),
                    "seed": case_seed,
                    "at": decision.at,
                    "candidates": list(decision.candidates),
                    "values": decision.values,
                    "card": decision.card,
                }
            )
    return {"format": FORMAT, "strategy": bot.id, "cases": cases}


def verify(bot: Bot, conformance: dict[str, Any]) -> list[str]:
    """Every way this runtime departs from the cases; empty when it conforms."""
    problems: list[str] = []
    for i, case in enumerate(conformance["cases"]):
        decision = bot.choose(View.from_json(case["view"]), Rng(case["seed"]))
        expected = case["values"]
        if decision.at != case["at"]:
            problems.append(f"case {i}: rule {decision.at}, expected {case['at']}")
        elif list(decision.candidates) != case["candidates"]:
            problems.append(
                f"case {i}: candidates {decision.candidates}, expected {case['candidates']}"
            )
        elif set(decision.values) != set(expected) or any(
            abs(decision.values[c] - v) > TOLERANCE for c, v in expected.items()
        ):
            problems.append(f"case {i}: values {decision.values}, expected {expected}")
        elif decision.card != case["card"]:
            problems.append(f"case {i}: chose {decision.card}, expected {case['card']}")
    return problems


#: Seeds whose boards every runtime must deal alike: the edges of the 32-bit
#: range, and a spread between.
BOARD_SEEDS = [0, 1, 2, 3, 42, 2**31 - 1, 2**31, 2**32 - 1] + [
    Rng(7).below(2**32) for _ in range(16)
]


def board_cases() -> dict[str, Any]:
    """`deal_board` for each of `BOARD_SEEDS`, as `boards.json` holds it."""
    cases = []
    for seed in BOARD_SEEDS:
        dealer, hands = deal_board(seed)
        cases.append(
            {"seed": seed, "dealer": dealer, "hands": {s: list(h) for s, h in hands.items()}}
        )
    return {"boards": cases}


def verify_boards(boards: dict[str, Any]) -> list[str]:
    """Every board this runtime deals differently; empty when it conforms."""
    problems: list[str] = []
    for case in boards["boards"]:
        dealer, hands = deal_board(case["seed"])
        got = {"dealer": dealer, "hands": {s: list(h) for s, h in hands.items()}}
        if got != {"dealer": case["dealer"], "hands": case["hands"]}:
            problems.append(f"board {case['seed']}: dealt differently")
    return problems
