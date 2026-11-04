"""`BySuit`: one value for each suit, clubs first."""

from __future__ import annotations

from collections.abc import Callable, Iterator
from typing import NamedTuple

from .suits import Suit


class BySuit[T](NamedTuple):
    """A value for each suit, in `Suit` order. It is a tuple of four, so it
    compares, hashes and sorts like one: `BySuit(2, 3, 3, 5)` is a shape with
    five spades."""

    clubs: T
    diamonds: T
    hearts: T
    spades: T

    @classmethod
    def each[V](cls, value: Callable[[Suit], V]) -> BySuit[V]:
        """`value` worked out for every suit."""
        c, d, h, s = (value(suit) for suit in Suit)
        return BySuit(c, d, h, s)

    def of(self, suit: str) -> T:
        return self[_INDEX[suit]]

    def items(self) -> Iterator[tuple[Suit, T]]:
        return zip(Suit, self, strict=True)


# Read in inner loops with a `Suit` or its letter, so the index is a plain lookup.
_INDEX = {s.value: i for i, s in enumerate(Suit)}
