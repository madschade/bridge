"""`Contract`: the level, strain, declarer and doubling an auction ends in.

`Contract.parse("4SX", "N")` is four spades doubled by North, written back as
`4SX by N`; `Auction.contract` gives the contract a finished auction reaches.
`result(contract, 10)` is how it went for declarer with ten tricks: `made, +1`
for `3N`.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import NotRequired, TypedDict

from .doubled import Doubled
from .seats import Seat
from .suits import Strain, Suit


class ContractJson(TypedDict):
    """A contract as a log or view writes it."""

    level: int
    denom: str
    declarer: str
    doubled: NotRequired[int]


@dataclass(frozen=True, slots=True)
class Contract:
    level: int
    denom: Strain
    declarer: Seat
    doubled: Doubled = Doubled.UNDOUBLED

    def __post_init__(self) -> None:
        if not 1 <= self.level <= 7 or self.denom not in Strain or self.declarer not in Seat:
            raise ValueError(f"not a contract: {self.level}{self.denom} by {self.declarer}")
        object.__setattr__(self, "denom", Strain(self.denom))
        object.__setattr__(self, "declarer", Seat(self.declarer))
        object.__setattr__(self, "doubled", Doubled(self.doubled))

    @classmethod
    def parse(cls, text: str, declarer: str) -> Contract:
        """`3N`, `4S`, `4SX`, `6HXX`; `NT` is accepted for `N`."""
        body = text.upper().replace("NT", "N")
        doubled = len(body) - len(body.rstrip("X"))
        body = body.rstrip("X")
        if len(body) != 2 or not body[0].isdigit() or doubled > Doubled.REDOUBLED:
            raise ValueError(f"not a contract: {text!r}")
        if body[1] not in Strain or declarer.upper() not in Seat:
            raise ValueError(f"not a contract: {text} by {declarer}")
        return cls(int(body[0]), Strain(body[1]), Seat(declarer.upper()), Doubled(doubled))

    @property
    def trump(self) -> Suit | None:
        return self.denom.suit

    @property
    def dummy(self) -> Seat:
        return self.declarer.partner

    @property
    def leader(self) -> Seat:
        """Who makes the opening lead: declarer's left-hand opponent."""
        return self.declarer.after()

    @property
    def tricks_needed(self) -> int:
        return self.level + 6

    @property
    def text(self) -> str:
        """`4SX`: level, strain and doubling, without the declarer."""
        return f"{self.level}{self.denom}{'X' * self.doubled}"

    def __str__(self) -> str:
        return f"{self.text} by {self.declarer}"

    def to_json(self) -> ContractJson:
        return ContractJson(
            level=self.level,
            denom=self.denom,
            declarer=self.declarer,
            doubled=self.doubled,
        )

    @classmethod
    def from_json(cls, d: ContractJson) -> Contract:
        return cls(
            d["level"], Strain(d["denom"]), Seat(d["declarer"]), Doubled(d.get("doubled", 0))
        )


def result(contract: Contract, tricks: int) -> str:
    """How `contract` went for declarer, who took `tricks`: `made`, `made, +1`,
    `down 2`."""
    over = tricks - contract.tricks_needed
    return "made" if over == 0 else f"made, +{over}" if over > 0 else f"down {-over}"
