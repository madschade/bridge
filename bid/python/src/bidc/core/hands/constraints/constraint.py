"""`Constraint`: the hands a rule needs, as an OR of `Term`s.

`hcp 13-21 | hcp 11-12, r20 20+` is two terms. A constraint has a mask, for
checking rules (`mask`), and a `when`, for export (`to_json`). Both are made
from its terms, so they admit the same hands.

`mask` leaves out where honours are (`top`, `ak`, `side-ak`), so for a
constraint that says it, `mask` holds every hand class some hand of which could
satisfy it. `local_mask` is exact, over a position's `Local`.

`to_json` turns the terms back into a readable `when` (`_factoring.py`).
"""

from __future__ import annotations

from dataclasses import dataclass, field

from bidc.core.hands.honours import Local, Placement
from bidc.core.hands.metrics import metric_kinds
from bidc.core.hands.models import HandClass
from bridgetypes.when import KEYS, Limits, When

from ._factoring import factored
from .bound import Bound
from .longer import Longer
from .note import Note
from .range import Range
from .term import Term

_ANY = Term()


@dataclass(frozen=True, slots=True)
class Constraint:
    """A disjunction of terms. Empty `terms` means unsatisfiable."""

    terms: tuple[Term, ...] = (_ANY,)
    _mask: int | None = field(default=None, compare=False, repr=False)
    #: A catch-all made at a refined position: its hands over that position's
    #: `Local` universe, which its terms ("any") cannot say. Valid only there.
    _fine: int | None = field(default=None, compare=False, repr=False)

    # -- construction --

    @staticmethod
    def any() -> Constraint:
        return Constraint((_ANY,))

    @staticmethod
    def never() -> Constraint:
        return Constraint(())

    @staticmethod
    def of(term: Term) -> Constraint:
        return Constraint((term,))

    @staticmethod
    def catchall(mask: int, fine: int | None = None) -> Constraint:
        """The hands no sibling claims, carried as a mask; it exports as `{}`.

        `{}` is enough because a consumer reaches the lowest-priority rule only
        when nothing else matched. `fine` is the same hands over a refined
        position's `Local`; `mask` is then their projection.
        """
        return Constraint((_ANY,), mask, fine)

    def is_any(self) -> bool:
        return self.terms == (_ANY,)

    def drop_masks(self) -> None:
        """Forget the cached masks, which `mask` and `local_mask` work out
        again from the terms. A catch-all keeps its mask: its terms say any."""
        if not self.is_any():
            object.__setattr__(self, "_mask", None)
        object.__setattr__(self, "_fine", None)

    # -- algebra --

    def conjoin(self, other: Constraint) -> Constraint:
        """AND: cross product of terms, dropping unsatisfiable pairs."""
        if self.is_any():
            return other
        if other.is_any():
            return self
        out: list[Term] = []
        for a in self.terms:
            for b in other.terms:
                t = a.conjoin(b)
                if t is not None and t not in out:
                    out.append(t)
        return Constraint(tuple(out))

    def disjoin(self, other: Constraint) -> Constraint:
        """OR: concatenate terms."""
        return Constraint(tuple(dict.fromkeys(self.terms + other.terms)))

    # -- masks --

    def has_honours(self) -> bool:
        """Does any term say which suit an honour is in?"""
        return any(t.has_honours() for t in self.terms)

    def mask(self) -> int:
        """The hand classes it admits: the union of its terms' masks. Leaves out
        where honours are; `local_mask` does not."""
        if self._mask is not None:
            return self._mask
        bits = 0
        for t in self.terms:
            bits |= t.mask()
        object.__setattr__(self, "_mask", bits)
        return bits

    def local_mask(self, local: Local) -> int:
        """Exact bitset over a position's refined universe."""
        if self._fine is not None:
            return self._fine
        bits = 0
        for t in self.terms:
            key = ("term", t)
            m = local._cache.get(key)
            if m is None:
                m = local.lift(t.mask())
                for metric, rng in t.placed():
                    m &= metric.local_mask(local, rng.min, rng.max)
                local._cache[key] = m
            bits |= m
        return bits

    def satisfiable(self) -> bool:
        return self.mask() != 0

    def holds(self, hc: HandClass, placement: Placement | None = None) -> bool:
        """Does a hand meet one of the terms? See `Term.holds`."""
        return any(t.holds(hc, placement) for t in self.terms)

    # -- export --

    @staticmethod
    def from_json(when: When) -> Constraint:
        """The constraint an exported `when` says: its top-level bounds, ANDed
        with one of its `anyOf` cases and with each group in `allOf`."""
        if unknown := when.keys() - KEYS:
            raise ValueError(f"unknown `when` key(s) {sorted(unknown)}")
        bounds = tuple(
            Bound(metric, Range.from_json(limits))
            for kind in metric_kinds()
            for metric, limits in kind.read(when)
        )
        out = Constraint.of(Term(bounds, Longer.read(when), Note.read(when)))
        if cases := when.get("anyOf"):
            choice = Constraint.never()
            for case in cases:
                choice = choice.disjoin(Constraint.from_json(case))
            out = out.conjoin(choice)
        for group in when.get("allOf", []):
            out = out.conjoin(Constraint.from_json(group))
        return out

    def to_json(self) -> When:
        """Its `when`, factored into shared parts and choices (`_factoring.py`)."""
        if not self.terms:
            # The compiler reports an unsatisfiable rule before export. If one
            # gets here it exports as an impossible range: `{}` would match
            # every hand.
            return When(hcp=Limits(min=99), notes=["unsatisfiable"])
        return factored(self.terms)

    def __str__(self) -> str:
        if not self.terms:
            return "never"
        return " | ".join(str(t) for t in self.terms)


def bounding(*bounds: Bound) -> Constraint:
    """The hands within every one of these bounds."""
    return Constraint.of(Term(bounds))
