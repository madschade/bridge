"""`BySeat`: one value for each seat, North first."""

from __future__ import annotations

from collections.abc import Iterator
from typing import NamedTuple

from .seats import Seat


class BySeat[T](NamedTuple):
    """A value for each seat, clockwise from North."""

    north: T
    east: T
    south: T
    west: T

    def of(self, seat: str) -> T:
        return self[_INDEX[seat]]

    def replace(self, seat: str, value: T) -> BySeat[T]:
        """The same values, with `seat`'s replaced by `value`."""
        i = _INDEX[seat]
        n, e, s, w = (value if j == i else v for j, v in enumerate(self))
        return BySeat(n, e, s, w)

    def items(self) -> Iterator[tuple[Seat, T]]:
        return zip(Seat, self, strict=True)


_INDEX = {s.value: i for i, s in enumerate(Seat)}
