"""`Longer`: one suit compared with another, `H>S`."""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from functools import cache

from bidc.core.hands.masks import mask_where, metric_bytes
from bidc.core.hands.metrics import Length
from bidc.core.hands.models import HandClass
from bridgetypes.when import LongerThan, When


@dataclass(frozen=True, slots=True)
class Longer:
    """`longer` has strictly more cards than `shorter` (or >= if or_equal)."""

    longer: str
    shorter: str
    or_equal: bool = False

    def holds(self, hc: HandClass) -> bool:
        a, b = hc.length(self.longer), hc.length(self.shorter)
        return a >= b if self.or_equal else a > b

    def mask(self) -> int:
        """The hand classes it holds for: the fast path of `holds`."""
        return _mask(self)

    def to_json(self) -> LongerThan:
        out = LongerThan(longer=self.longer, shorter=self.shorter)
        if self.or_equal:
            out.update(LongerThan(longer=self.longer, shorter=self.shorter, orEqual=True))
        return out

    @staticmethod
    def when(held: Sequence[Longer]) -> When:
        return When(longer=[lg.to_json() for lg in held])

    @staticmethod
    def read(when: When) -> tuple[Longer, ...]:
        """The comparisons a `when` holds: what `when` wrote."""
        return tuple(
            Longer(lg["longer"], lg["shorter"], lg.get("orEqual", False))
            for lg in when.get("longer", [])
        )

    def __str__(self) -> str:
        return f"{self.longer}{'>=' if self.or_equal else '>'}{self.shorter}"


@cache
def _mask(lg: Longer) -> int:
    a, b = metric_bytes(Length(lg.longer)), metric_bytes(Length(lg.shorter))
    flags = bytes(
        49 if (x >= y if lg.or_equal else x > y) else 48 for x, y in zip(a, b, strict=True)
    )
    return mask_where(flags)
