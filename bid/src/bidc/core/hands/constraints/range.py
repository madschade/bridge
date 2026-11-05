"""`Range`: the interval a metric is bounded to, `15-17` or `5+`."""

from __future__ import annotations

from dataclasses import dataclass

from bridgetypes.when import Limits


@dataclass(frozen=True, slots=True)
class Range:
    """A closed interval with optional bounds. `None` means unbounded."""

    min: int | None = None
    max: int | None = None

    def contains(self, v: int) -> bool:
        if self.min is not None and v < self.min:
            return False
        return not (self.max is not None and v > self.max)

    def intersect(self, other: Range) -> Range | None:
        """The values in both, or None if they share none."""
        lo = _max_opt(self.min, other.min)
        hi = _min_opt(self.max, other.max)
        if lo is not None and hi is not None and lo > hi:
            return None
        return Range(lo, hi)

    def shift(self, d: int) -> Range:
        """Both bounds moved by `d`, for a partnership total resolved against a
        known part. A floor at or below zero is no floor. A ceiling below zero is
        kept, and admits no hand."""
        lo = None if self.min is None or self.min + d <= 0 else self.min + d
        hi = None if self.max is None else self.max + d
        return Range(lo, hi)

    @staticmethod
    def from_json(limits: Limits) -> Range:
        return Range(limits.get("min"), limits.get("max"))

    def to_json(self) -> Limits:
        out = Limits()
        if self.min is not None:
            out.update(Limits(min=self.min))
        if self.max is not None:
            out.update(Limits(max=self.max))
        return out

    def __str__(self) -> str:
        if self.min is not None and self.max is not None:
            return f"{self.min}-{self.max}" if self.min != self.max else str(self.min)
        if self.min is not None:
            return f"{self.min}+"
        if self.max is not None:
            return f"<={self.max}"
        return "any"


def _max_opt(a: int | None, b: int | None) -> int | None:
    return b if a is None else a if b is None else max(a, b)


def _min_opt(a: int | None, b: int | None) -> int | None:
    return b if a is None else a if b is None else min(a, b)
