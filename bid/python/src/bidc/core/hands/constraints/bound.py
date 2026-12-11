"""`Bound`: one metric within a range, `hcp 15-17`."""

from __future__ import annotations

from dataclasses import dataclass

from bidc.core.hands.metrics import Metric

from .range import Range


@dataclass(frozen=True, slots=True)
class Bound:
    """One atom: a metric held within a range."""

    metric: Metric
    range: Range

    def __str__(self) -> str:
        return f"{self.metric.label()} {self.range}"
