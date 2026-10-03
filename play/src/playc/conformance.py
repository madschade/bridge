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

from .cards import DENOMS, SEATS, random_deal
from .compile import FORMAT
from .engine import Contract, Table, View
from .rng import Rng
from .runtime import Bot

#: Values are compared to this tolerance, for runtimes whose float arithmetic
#: rounds differently.
TOLERANCE = 1e-9


def generate(bot: Bot, *, deals: int = 4, per_deal: int = 4, seed: int = 1) -> dict[str, Any]:
    rng = Rng(seed)
    cases: list[dict[str, Any]] = []
    for _ in range(deals):
        contract = Contract(1 + rng.below(7), DENOMS[rng.below(5)], SEATS[rng.below(4)])
        table = Table(random_deal(rng), contract)
        for turn in sorted(rng.below(52) for _ in range(per_deal)):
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
