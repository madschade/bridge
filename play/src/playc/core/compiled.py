"""The compiled form of a strategy: the JSON in `strategy.json`, as types.

In: nothing; this module only declares. Out: the `TypedDict`s the parser
builds expressions as, `export.strategy` writes, the Python runtime
interprets and the TypeScript export compiles, and `ExprKind`, the kind of
value an expression stands for.

An expression is a JSON object told apart by its keys:

- cards    `{"set": "legal"}`, `{"set": "hand", "seat": "partner"}`,
           `{"pick": "lowest", "n": 1, "of": <cards>}`, `{"in": <suit>, "of": <cards>}`,
           `{"filter": "honours", "of": <cards>}`, `{"heading": 3, "of": <cards>}`, ...
- suits    `{"suit": "led"}`, `{"suit-of": <cards>}`
- numbers  `{"num": 2}`, `{"count": <cards>}`, `{"rank": <cards>}`, `{"number": "tricks-for-us"}`,
           `{"op": "+", "args": [<number>, <number>]}`
- tests    `{"and": [<test>, ...]}`, `{"not": <test>}`, `{"any": <cards>}`, `{"no": <cards>}`,
           `{"test": "partner-winning"}`, `{"cmp": ">=", "args": [<number>, <number>]}`
"""

from __future__ import annotations

from enum import StrEnum
from typing import Literal, NotRequired, TypedDict

from .facts import On


class ExprKind(StrEnum):
    """What an expression stands for, and so what a `def` or a term is."""

    CARDS = "cards"
    NUMBER = "number"
    TEST = "test"


# --- cards -------------------------------------------------------------------


class NamedSet(TypedDict):
    """One of `facts.SETS`, or `it`, the card being judged."""

    set: str


class SeatSet(TypedDict):
    """One of `facts.SEAT_SETS`, for the seat one of `facts.SEAT_WORDS` names."""

    set: str
    seat: str


class Pick(TypedDict):
    """The `n`th card by one of `facts.PICKS`."""

    pick: str
    n: int
    of: CardsExpr


InSuit = TypedDict("InSuit", {"in": "SuitExpr", "of": "CardsExpr"})
NotInSuit = TypedDict("NotInSuit", {"not-in": "SuitExpr", "of": "CardsExpr"})


class Above(TypedDict):
    above: CardsExpr
    of: CardsExpr


class Below(TypedDict):
    below: CardsExpr
    of: CardsExpr


Except = TypedDict("Except", {"except": "CardsExpr", "of": "CardsExpr"})


class Filter(TypedDict):
    """One of `facts.PLAIN_FILTERS`."""

    filter: str
    of: CardsExpr


class Heading(TypedDict):
    """The cards heading a sequence of at least `heading` cards."""

    heading: int
    of: CardsExpr


CardsExpr = (
    NamedSet | SeatSet | Pick | InSuit | NotInSuit | Above | Below | Except | Filter | Heading
)


# --- suits -------------------------------------------------------------------


class NamedSuit(TypedDict):
    """One of `facts.SUITS_NAMED`."""

    suit: str


SuitOf = TypedDict("SuitOf", {"suit-of": "CardsExpr"})

SuitExpr = NamedSuit | SuitOf


# --- numbers -----------------------------------------------------------------


class Num(TypedDict):
    num: int


class Count(TypedDict):
    count: CardsExpr


class RankOf(TypedDict):
    """The rank of the highest card: 2 for a two up to 14 for an ace, 0 for none."""

    rank: CardsExpr


class NamedNumber(TypedDict):
    """One of `facts.NUMBERS`."""

    number: str


class Arith(TypedDict):
    """`+`, `-` or `*` of two numbers."""

    op: str
    args: list[NumberExpr]


NumberExpr = Num | Count | RankOf | NamedNumber | Arith


# --- tests -------------------------------------------------------------------


And = TypedDict("And", {"and": "list[TestExpr]"})
Not = TypedDict("Not", {"not": "TestExpr"})


class AnyOf(TypedDict):
    """The set holds a card."""

    any: CardsExpr


class NoneOf(TypedDict):
    """The set is empty."""

    no: CardsExpr


class NamedTest(TypedDict):
    """One of `facts.CONDITIONS`."""

    test: str


class Compare(TypedDict):
    """One of `facts.COMPARISONS` between two numbers."""

    cmp: str
    args: list[NumberExpr]


TestExpr = And | Not | AnyOf | NoneOf | NamedTest | Compare

Expr = CardsExpr | NumberExpr | TestExpr

#: A `def` or a term, read: its kind and its expression.
Term = (
    tuple[Literal[ExprKind.CARDS], CardsExpr]
    | tuple[Literal[ExprKind.NUMBER], NumberExpr]
    | tuple[Literal[ExprKind.TEST], TestExpr]
)


# --- strategies --------------------------------------------------------------

Direction = Literal["maximizing", "minimizing"]

#: Where a look-ahead plays on: `with` the strategy every seat plays, for
#: `tricks` more tricks, or to the end of the hand when None.
LookAheadJson = TypedDict("LookAheadJson", {"with": str, "tricks": int | None})


class RuleBody(TypedDict):
    """A rule's keys before `at`, which comes last."""

    play: CardsExpr
    maximizing: NotRequired[NumberExpr]
    minimizing: NotRequired[NumberExpr]
    when: NotRequired[TestExpr]
    #: Percent of the times the rule applies that it is followed.
    chance: NotRequired[int]
    lookAhead: NotRequired[LookAheadJson]
    #: How many deals of the unseen cards to imagine.
    deals: NotRequired[int]
    why: NotRequired[str]


class RuleJson(RuleBody):
    #: The rule's source, as `file:line`.
    at: str


class SituationJson(TypedDict):
    on: On
    at: str
    rules: list[RuleJson]


class BodyJson(TypedDict):
    """How one strategy plays: its visibility, and its situations most specific first."""

    visibility: str
    situations: list[SituationJson]


class HeadJson(TypedDict):
    """What a compiled strategy is: its keys before its body."""

    format: int
    id: str
    name: str
    summary: str
    extends: NotRequired[str]
    #: The convention played for each agreement.
    agreements: NotRequired[dict[str, str]]


class StrategyJson(HeadJson, BodyJson):
    """`strategy.json`: a strategy, and the body of every other strategy its
    look-aheads reach, by id."""

    library: dict[str, BodyJson]


def measure(rule: RuleBody) -> tuple[Direction, NumberExpr] | None:
    """Whether the rule judges its candidates, and by what number."""
    if "maximizing" in rule:
        return "maximizing", rule["maximizing"]
    if "minimizing" in rule:
        return "minimizing", rule["minimizing"]
    return None
