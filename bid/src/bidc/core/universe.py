"""`Universe`: which universe a position is proved over, coarse or refined.

The coarse universe is every hand class. A position where a rule says which
suit an honour is in is proved over a refined one instead (`honours.Local`):
the coarse masks are lifted into it, and what a call shows is projected back
out for the state.
"""

from __future__ import annotations

from bidc.core.hands.constraints.constraint import Constraint
from bidc.core.hands.honours import Local
from bidc.core.hands.masks import witnesses


class Universe:
    """Masks over the coarse universe, or over a refined `Local`."""

    def __init__(self, local: Local | None = None) -> None:
        self.local = local

    def mask(self, c: Constraint) -> int:
        return c.local_mask(self.local) if self.local else c.mask()

    def lift(self, coarse: int) -> int:
        return self.local.lift(coarse) if self.local else coarse

    def project(self, m: int) -> int:
        return self.local.project(m) if self.local else m

    def catchall(self, gap: int) -> Constraint:
        if self.local:
            return Constraint.catchall(self.local.project(gap), gap)
        return Constraint.catchall(gap)

    def witnesses(self, m: int, limit: int = 3) -> list[str]:
        if self.local:
            return self.local.witnesses(m, limit)
        return [str(w) for w in witnesses(m, limit)]


#: The coarse universe.
COARSE = Universe()
