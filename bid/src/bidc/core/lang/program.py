"""`Program`: a system's declarations, read and before compiling."""

from __future__ import annotations

import difflib
from dataclasses import dataclass, field
from typing import NamedTuple

from .errors import Loc, SourceError
from .rule_set import RuleSet


class Def(NamedTuple):
    """A `def`: a named constraint, as written, and where."""

    body: str
    loc: Loc


@dataclass(slots=True)
class Program:
    """Everything parsed, before expansion."""

    system_id: str = ""
    system_name: str = ""
    system_summary: str = ""
    defs: dict[str, Def] = field(default_factory=dict)
    blocks: dict[str, RuleSet] = field(default_factory=dict)
    root: RuleSet | None = None
    #: Situation-keyed rule sets, most specific first (sorted at parse time).
    situations: list[RuleSet] = field(default_factory=list)
    max_depth: int = 24

    def lookup(self, name: str, loc: Loc | None) -> RuleSet:
        rs = self.blocks.get(name)
        if rs is None:
            near = difflib.get_close_matches(name, list(self.blocks), n=1, cutoff=0.6)
            raise SourceError(
                loc,
                f"no block or ladder named {name!r}",
                f"did you mean {near[0]!r}?" if near else "declare it with `block` or `ladder`",
            )
        return rs
