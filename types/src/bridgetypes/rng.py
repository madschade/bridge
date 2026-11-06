"""The random number generator every runtime implements identically.

SplitMix64. Dealing, bots, deal sampling and selectors draw only from this, so
a seed deals the same board, and a strategy given the same view and seed
chooses the same card, in every runtime, which is what makes a conformance
file checkable.
"""

from __future__ import annotations

from typing import TypeVar

T = TypeVar("T")

MASK = (1 << 64) - 1


class Rng:
    def __init__(self, seed: int) -> None:
        self.state = seed & MASK

    def next_u64(self) -> int:
        self.state = (self.state + 0x9E3779B97F4A7C15) & MASK
        z = self.state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK
        return z ^ (z >> 31)

    def below(self, n: int) -> int:
        """An integer in `[0, n)`, as `next_u64() % n`."""
        if n <= 0:
            raise ValueError("below() needs a positive bound")
        return self.next_u64() % n

    def unit(self) -> float:
        """A float in `[0, 1)` from the top 53 bits."""
        return (self.next_u64() >> 11) / float(1 << 53)

    def shuffle(self, xs: list[T]) -> None:
        """Fisher-Yates, from the last element down."""
        for i in range(len(xs) - 1, 0, -1):
            j = self.below(i + 1)
            xs[i], xs[j] = xs[j], xs[i]

    def choice(self, xs: list[T]) -> T:
        return xs[self.below(len(xs))]

    def fork(self) -> Rng:
        """An independent generator seeded from this one's next draw."""
        return Rng(self.next_u64())
