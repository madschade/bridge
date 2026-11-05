"""Calls: a bid, a pass, a double or a redouble.

Each is its own type, so only a bid has a level and a strain, and code that
needs them asks `isinstance(call, Bid)` and gets a `Bid`. `Call` is the union.
Each type answers for itself what kind of action it is (`acts`, `enters`), so a
question about calls in general needs no test of which type a call is.
A call's `segment` is its spelling in an auction path: `1C`, `3N`, `P`, `X`,
`XX`.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import cache
from typing import ClassVar, NotRequired, TypedDict

from .suits import Strain


class CallJson(TypedDict):
    """A call as an export writes it: its kind, and a bid's level and strain."""

    kind: str
    level: NotRequired[int]
    strain: NotRequired[str]


@dataclass(frozen=True, slots=True)
class Bid:
    #: What kind of call this is, as `to_json` names it.
    kind: ClassVar[str] = "bid"
    #: Anything but a pass: the call does something.
    acts: ClassVar[bool] = True
    #: A bid or a double: how a side comes into an auction.
    enters: ClassVar[bool] = True
    level: int
    strain: Strain

    def __post_init__(self) -> None:
        if not 1 <= self.level <= 7 or self.strain not in Strain:
            raise ValueError(f"illegal bid {self.level}{self.strain}")
        object.__setattr__(self, "strain", Strain(self.strain))

    @property
    def rank(self) -> int:
        """Order among bids: 1C is 0, 7N is 34."""
        return (self.level - 1) * 5 + self.strain.order

    @property
    def segment(self) -> str:
        return f"{self.level}{self.strain}"

    @property
    def display(self) -> str:
        return f"{self.level}{self.strain.symbol}"

    def to_json(self) -> CallJson:
        return CallJson(kind=self.kind, level=self.level, strain=self.strain)

    def __str__(self) -> str:
        return self.segment


@dataclass(frozen=True, slots=True)
class Pass:
    kind: ClassVar[str] = "pass"
    acts: ClassVar[bool] = False
    enters: ClassVar[bool] = False
    segment: ClassVar[str] = "P"
    display: ClassVar[str] = "Pass"

    def to_json(self) -> CallJson:
        return CallJson(kind=self.kind)

    def __str__(self) -> str:
        return self.segment


@dataclass(frozen=True, slots=True)
class Double:
    kind: ClassVar[str] = "double"
    acts: ClassVar[bool] = True
    enters: ClassVar[bool] = True
    segment: ClassVar[str] = "X"
    display: ClassVar[str] = "X"

    def to_json(self) -> CallJson:
        return CallJson(kind=self.kind)

    def __str__(self) -> str:
        return self.segment


@dataclass(frozen=True, slots=True)
class Redouble:
    kind: ClassVar[str] = "redouble"
    acts: ClassVar[bool] = True
    enters: ClassVar[bool] = False
    segment: ClassVar[str] = "XX"
    display: ClassVar[str] = "XX"

    def to_json(self) -> CallJson:
        return CallJson(kind=self.kind)

    def __str__(self) -> str:
        return self.segment


type Call = Bid | Pass | Double | Redouble

PASS = Pass()
DOUBLE = Double()
REDOUBLE = Redouble()


@cache
def all_bids() -> tuple[Bid, ...]:
    """Every bid, lowest first: 1C to 7N."""
    return tuple(Bid(level, strain) for level in range(1, 8) for strain in Strain)


def parse_call(segment: str) -> Call:
    """A call from its segment; `1NT` is read as `1N`."""
    match segment:
        case "P":
            return PASS
        case "X":
            return DOUBLE
        case "XX":
            return REDOUBLE
    if len(segment) == 2 and segment[0].isdigit():
        if segment[1] not in Strain:
            raise ValueError(f"illegal bid {segment}")
        return Bid(int(segment[0]), Strain(segment[1]))
    if segment.upper().endswith("NT") and segment[0].isdigit():
        return Bid(int(segment[0]), Strain.NOTRUMP)
    raise ValueError(f"not a call: {segment!r}")


def call_from_json(data: CallJson) -> Call:
    """The call `to_json` wrote."""
    match data:
        case {"kind": Bid.kind, "level": level, "strain": strain}:
            return Bid(level, Strain(strain))
        case {"kind": Pass.kind}:
            return PASS
        case {"kind": Double.kind}:
            return DOUBLE
        case {"kind": Redouble.kind}:
            return REDOUBLE
    raise ValueError(f"not a call: {data!r}")
