"""`Records`: what the walk notes as it goes, reported once it ends.

Gaps, rule sets that leave hands without a call, rules never chosen, `else`
rules never needed, and positions cut at max-depth. Each is one per rule, set or
position, not one per auction, so a shared subtree is counted once.
`absorb` merges another walk's records, for `parallel.py`.
"""

from __future__ import annotations

import collections
from dataclasses import dataclass, field

from bidc.core.hands.masks import witnesses
from bidc.core.lang.call_rule import CallRule
from bidc.core.lang.errors import Loc
from bidc.core.lang.rule_set import RuleSet
from bridgetypes.calls import Call

from .graph import Diagnostic, Level


@dataclass(frozen=True, slots=True)
class Gap:
    """A position no situation describes."""

    #: What an `on` guard would have to say to describe it: `responder,
    #: contested, turn 2`.
    signature: str
    #: An auction reaching it.
    path: str
    #: Its `position_id`.
    position: str


@dataclass(slots=True)
class Partial:
    """A rule set without `cover` that left some hands with no call."""

    rule_set: RuleSet
    #: How many positions it did so at.
    positions: int
    #: The first one, and the hands left there.
    path: str
    left: int


@dataclass(slots=True)
class RuleUse:
    """A rule that applied somewhere, and whether it was ever chosen."""

    rule: CallRule
    call: Call
    path: str
    #: The higher-priority calls that took its hands where it first went
    #: unchosen.
    taken_by: list[str]
    chosen: bool


@dataclass(slots=True)
class ElseUse:
    """A bare `else` rule, and whether any hand was ever left for it."""

    rule: CallRule
    call: Call
    path: str
    needed: bool


@dataclass(slots=True)
class Records:
    """Everything the end-of-run reports need."""

    gaps: list[Gap] = field(default_factory=list)
    partial: dict[Loc, Partial] = field(default_factory=dict)
    rules: dict[Loc, RuleUse] = field(default_factory=dict)
    elses: dict[Loc, ElseUse] = field(default_factory=dict)
    depth_capped: list[str] = field(default_factory=list)
    _gap_positions: set[str] = field(default_factory=set, init=False, repr=False)

    # -- noting --

    def gap(self, gap: Gap) -> None:
        if gap.position not in self._gap_positions:
            self._gap_positions.add(gap.position)
            self.gaps.append(gap)

    def has_gap(self, position: str) -> bool:
        return position in self._gap_positions

    def left_hands(self, rule_set: RuleSet, path: str, left: int) -> None:
        self._partial(Partial(rule_set, 1, path, left))

    def chosen(self, rule: CallRule, call: Call, path: str) -> None:
        self._rule(RuleUse(rule, call, path, [], chosen=True))

    def unchosen(self, rule: CallRule, call: Call, path: str, taken_by: list[str]) -> None:
        if rule.loc not in self.rules:
            self.rules[rule.loc] = RuleUse(rule, call, path, taken_by, chosen=False)

    def else_seen(self, rule: CallRule, call: Call, path: str, *, needed: bool) -> None:
        self._else(ElseUse(rule, call, path, needed))

    # -- merging --

    def _partial(self, p: Partial) -> None:
        have = self.partial.setdefault(p.rule_set.loc, Partial(p.rule_set, 0, p.path, p.left))
        have.positions += p.positions

    def _rule(self, use: RuleUse) -> None:
        have = self.rules.setdefault(use.rule.loc, use)
        have.chosen = have.chosen or use.chosen

    def _else(self, use: ElseUse) -> None:
        have = self.elses.setdefault(use.rule.loc, use)
        have.needed = have.needed or use.needed

    def absorb(self, other: Records) -> None:
        """Add another walk's records to these."""
        for g in other.gaps:
            self.gap(g)
        for p in other.partial.values():
            self._partial(p)
        for use in other.rules.values():
            self._rule(RuleUse(use.rule, use.call, use.path, use.taken_by, use.chosen))
        for e in other.elses.values():
            self._else(ElseUse(e.rule, e.call, e.path, e.needed))
        self.depth_capped.extend(other.depth_capped)

    # -- reporting --

    def report(self, max_depth: int) -> list[Diagnostic]:
        """The end-of-run diagnostics."""
        out = []
        if self.gaps:
            out.append(Diagnostic(Level.WARNING, self._gap_report()))
        if self.partial:
            out.append(Diagnostic(Level.WARNING, self._partial_report()))
        for use in self.rules.values():
            if not use.chosen:
                out.append(
                    Diagnostic(
                        Level.WARNING,
                        f"{use.call.segment} is never chosen anywhere it applies: a "
                        f"higher-priority call ({', '.join(use.taken_by)}) takes every hand",
                        use.rule.loc,
                        use.path,
                        "raise its priority, or narrow the sibling",
                    )
                )
        for e in self.elses.values():
            if not e.needed:
                out.append(
                    Diagnostic(
                        Level.WARNING,
                        f"`else` on {e.call.segment} is unreachable everywhere it applies: "
                        "the other rules always claim every hand",
                        e.rule.loc,
                        e.path,
                        "remove it, or narrow a sibling",
                    )
                )
        if self.depth_capped:
            out.append(
                Diagnostic(
                    Level.INFO,
                    f"{len(self.depth_capped)} position(s) stopped at max-depth {max_depth}",
                    hint=f"first: {self.depth_capped[0]}",
                )
            )
        return out

    def _gap_report(self) -> str:
        """The situations still to write, worst first: those after a forcing
        call, then by how many positions each covers."""
        groups: dict[str, list[str]] = collections.defaultdict(list)
        for g in self.gaps:
            groups[g.signature].append(g.path)

        def rank(item: tuple[str, list[str]]) -> tuple[int, int]:
            sig, paths = item
            return (0 if "forcing" in sig else 1, -len(paths))

        lines = [
            f"{len(self.gaps)} position(s) have no rule "
            f"({len(groups)} distinct situations to write)"
        ]
        for sig, paths in sorted(groups.items(), key=rank):
            lines.append(f"       {len(paths):>5}  {sig}")
            lines.append(f"              e.g. {paths[0]}")
        return "\n".join(lines)

    def _partial_report(self) -> str:
        rows = sorted(self.partial.values(), key=lambda p: -p.positions)
        total = sum(p.positions for p in rows)
        lines = [
            f"{total} position(s) leave some hands without a call "
            f"({len(rows)} rule set(s) without `cover`)"
        ]
        for p in rows:
            where = p.rule_set.guard or p.rule_set.name
            lines.append(f"       {p.positions:>5}  {p.rule_set.loc}: {where}")
            lines.append(
                f"              e.g. {p.path}: {', '.join(str(w) for w in witnesses(p.left, 2))}"
            )
        return "\n".join(lines)
