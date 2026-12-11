"""The checks on one position's calls: cover, `else`, and overlap.

Each takes the position's `Match`es, a call each with the hands its rule
needs, over the position's `Universe`, and gives the diagnostics it finds.
"""

from __future__ import annotations

from collections.abc import Iterator, Sequence
from dataclasses import dataclass

from bidc.core.hands.constraints.constraint import Constraint
from bidc.core.hands.masks import popcount
from bidc.core.lang.call_rule import CallRule
from bidc.core.lang.rule_set import RuleSet
from bridgetypes.calls import Call

from .graph import Diagnostic, Level
from .universe import Universe


@dataclass(frozen=True, slots=True)
class Match:
    """A rule that applies at a position: its call, the hands it needs there,
    and its priority."""

    rule: CallRule
    call: Call
    promise: Constraint
    priority: int


def uncovered(matches: Sequence[Match], reachable: int, u: Universe) -> int:
    """The hands that reach the position and that no call takes."""
    union = 0
    for m in matches:
        union |= u.mask(m.promise)
    return reachable & ~union


def cover_failure(active: RuleSet, gap: int, reachable: int, u: Universe, path: str) -> Diagnostic:
    """`cover` fails: `gap` is the hands no call takes."""
    return Diagnostic(
        Level.ERROR,
        f"`cover` fails in {active.kind} {active.name!r}: {popcount(gap)} of "
        f"{popcount(reachable)} reachable hand classes match no call here",
        active.loc,
        path,
        "uncovered examples: "
        + ", ".join(u.witnesses(gap))
        + "\n         add a branch for them, or widen a range",
    )


def check_else(
    matches: Sequence[Match], reachable: int, u: Universe, path: str
) -> Iterator[Diagnostic]:
    """An `else` rule with a constraint of its own must be exactly the hands its
    siblings leave: none left unclaimed, and none shared with a sibling at its
    priority or below. Hands a higher-priority sibling also takes are fine:
    that sibling wins them."""
    for m in matches:
        if not m.rule.is_else or not m.rule.when.strip():
            continue
        peers = 0
        betters = 0
        for other in matches:
            if other.rule is m.rule:
                continue
            if other.priority > m.priority:
                betters |= u.mask(other.promise)
            else:
                peers |= u.mask(other.promise)
        mine = u.mask(m.promise) & reachable

        unclaimed = reachable & ~(mine | peers | betters)
        if unclaimed:
            yield Diagnostic(
                Level.ERROR,
                f"`else` on {m.call.segment} is too narrow: {popcount(unclaimed)} "
                "hand class(es) match no call at all",
                m.rule.loc,
                path,
                "unclaimed examples: "
                + ", ".join(u.witnesses(unclaimed))
                + "\n         widen this rule, or add a sibling that claims them",
            )

        ambiguous = mine & peers
        if ambiguous:
            yield Diagnostic(
                Level.ERROR,
                f"`else` on {m.call.segment} overlaps a sibling at the same "
                f"priority on {popcount(ambiguous)} hand class(es)",
                m.rule.loc,
                path,
                "overlapping examples: "
                + ", ".join(u.witnesses(ambiguous))
                + "\n         narrow this rule, or give the sibling a higher "
                "`priority` so the matcher has a reason to prefer it",
            )


def check_overlap(matches: Sequence[Match], u: Universe, path: str) -> Iterator[Diagnostic]:
    """Two calls at the same priority that both fit some hand."""
    for i, a in enumerate(matches):
        for b in matches[i + 1 :]:
            if a.priority != b.priority:
                continue
            overlap = u.mask(a.promise) & u.mask(b.promise)
            if overlap == 0:
                continue
            yield Diagnostic(
                Level.WARNING,
                f"{a.call.segment} and {b.call.segment} both match "
                f"{popcount(overlap)} hand class(es) at equal priority",
                b.rule.loc,
                path,
                f"example: {u.witnesses(overlap, 1)[0]}\n"
                "         the matcher would break the tie by file order; "
                "set `priority`, or narrow a range",
            )
