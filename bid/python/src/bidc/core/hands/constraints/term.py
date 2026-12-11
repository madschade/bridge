"""`Term`: an AND of atoms — bounds on metrics (`Bound`), suit comparisons
(`Longer`) and notes (`Note`). `hcp 15-17, S<=4, "strong"` is one term."""

from __future__ import annotations

from dataclasses import dataclass, replace
from functools import cache
from itertools import groupby

from bidc.core.hands.honours import Placed, Placement
from bidc.core.hands.masks import full_mask, metric_mask
from bidc.core.hands.metrics import Metric
from bidc.core.hands.models import HandClass
from bridgetypes.when import When

from .bound import Bound
from .longer import Longer
from .note import Note
from .range import Range


@dataclass(frozen=True, slots=True)
class Term:
    """A conjunction of atoms: bounds, suit comparisons and notes.

    `bounds` hold one per metric, in metric order (`Metric.sort_key`), whatever
    order they are given in, so two terms bounding the same metrics alike are
    equal. A hand can show support points in more than one suit (the `sp` it
    shows for diamonds and the `sp` it shows for spades): each is its own
    metric, `SupportPoints("D")` and `SupportPoints("S")`.
    """

    bounds: tuple[Bound, ...] = ()
    longer: tuple[Longer, ...] = ()
    notes: tuple[Note, ...] = ()

    def __post_init__(self) -> None:
        ordered = tuple(sorted(self.bounds, key=lambda b: b.metric.sort_key()))
        if len({b.metric for b in ordered}) != len(ordered):
            raise ValueError(f"a term bounds a metric twice: {self.bounds}")
        object.__setattr__(self, "bounds", ordered)

    def bound(self, metric: Metric) -> Range | None:
        return next((b.range for b in self.bounds if b.metric == metric), None)

    def placed(self) -> list[tuple[Placed, Range]]:
        """The bounds on where honours are, which only a `Local` measures."""
        return [(b.metric, b.range) for b in self.bounds if isinstance(b.metric, Placed)]

    def has_honours(self) -> bool:
        """Does this term say which suit an honour is in?"""
        return bool(self.placed())

    def coarse(self) -> Term:
        """This term without its bounds on where honours are."""
        if not self.has_honours():
            return self
        kept = tuple(b for b in self.bounds if not isinstance(b.metric, Placed))
        return replace(self, bounds=kept)

    # -- evaluation --

    def holds(self, hc: HandClass, placement: Placement | None = None) -> bool:
        """Does a hand of class `hc` meet every bound? Where its honours are is
        not a fact of a hand class, so a bound on that is met only by a real
        hand's `placement`, and is left out without one. `notes` are text for
        people."""
        for b in self.bounds:
            if isinstance(b.metric, Placed):
                if placement is not None and not b.range.contains(b.metric.count(placement)):
                    return False
            elif not b.range.contains(b.metric.measure(hc)):
                return False
        return all(lg.holds(hc) for lg in self.longer)

    def mask(self) -> int:
        """The hand classes it holds for, exactly as `holds`: the intersection of
        its atoms' masks, each computed once over the universe and cached."""
        return _mask(self.coarse())

    # -- algebra --

    def conjoin(self, other: Term) -> Term | None:
        """Intersect two terms: a metric bounded in both intersects, the rest sit
        side by side. None if a metric's ranges do not meet."""
        ranges = {b.metric: b.range for b in self.bounds}
        for b in other.bounds:
            held = ranges.get(b.metric)
            if held is None:
                ranges[b.metric] = b.range
            elif (merged := held.intersect(b.range)) is None:
                return None
            else:
                ranges[b.metric] = merged
        return Term(
            tuple(Bound(m, r) for m, r in ranges.items()),
            tuple(dict.fromkeys(self.longer + other.longer)),
            tuple(dict.fromkeys(self.notes + other.notes)),
        )

    # -- export --

    def to_json(self) -> When:
        out = When()
        # A term's bounds are in metric order, so each metric's are together.
        for kind, bounds in groupby(self.bounds, key=lambda b: type(b.metric)):
            out.update(kind.when([(b.metric, b.range.to_json()) for b in bounds]))
        if self.longer:
            out.update(Longer.when(self.longer))
        if self.notes:
            out.update(Note.when(self.notes))
        return out

    def __str__(self) -> str:
        parts = [str(atom) for atom in (*self.bounds, *self.longer, *self.notes)]
        return ", ".join(parts) if parts else "any"


@cache
def _mask(t: Term) -> int:
    bits = full_mask()
    for b in t.bounds:
        bits &= metric_mask(b.metric, b.range.min, b.range.max)
    for lg in t.longer:
        bits &= lg.mask()
    return bits
