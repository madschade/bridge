"""`BySide`: one value for each partnership, North-South first."""

from __future__ import annotations

from collections.abc import Iterator
from typing import NamedTuple

from .seats import Side


class BySide[T](NamedTuple):
    """A value for each partnership."""

    ns: T
    ew: T

    def of(self, side: str) -> T:
        return self.ns if side == Side.NS else self.ew

    def replace(self, side: str, value: T) -> BySide[T]:
        """The same values, with `side`'s replaced by `value`."""
        return BySide(value, self.ew) if side == Side.NS else BySide(self.ns, value)

    def items(self) -> Iterator[tuple[Side, T]]:
        return zip(Side, self, strict=True)
