"""Partnership totals: a bound on what the two hands hold together, turned into
a bound on this hand against what partner is known to hold (`Bounds`).

Facing a 15-17 1NT, `team-hcp 25+` is `hcp 10+`; `team S 8+` facing a promised
five spades is `S 3+`; `team-aces 4` facing an answer of "none or all four" is
whichever counts make four with what partner can hold. The result is a plain
constraint on this hand, so nothing new reaches the export or the matcher.
"""

from __future__ import annotations

from enum import StrEnum

from bridgetypes.deck import PER_RANK
from bridgetypes.ranks import Rank

from .constraints.bound import Bound
from .constraints.constraint import Constraint, bounding
from .constraints.range import Range
from .constraints.term import Term
from .metrics import ACES, HCP, KINGS, Length, Metric, SupportPoints
from .models import QJ_HCP, Bounds, Spread


class Reading(StrEnum):
    """Which of partner's values a total counts on, by the end of its word:
    `team-hcp` the least, `team-hcp-max` the most, `team-hcp-mid` the median."""

    LEAST = ""
    MOST = "max"
    MIDDLE = "mid"

    def of(self, spread: Spread) -> int:
        match self:
            case Reading.LEAST:
                return spread.lo
            case Reading.MOST:
                return spread.hi
            case Reading.MIDDLE:
                return spread.mid


def team_length(partner: Bounds, suit: str, want: Range) -> Constraint:
    """`team S 8+`: our cards in `suit` and partner's fewest."""
    return _less(Length(suit), want, partner.min_length.of(suit))


def team_hcp(partner: Bounds, reading: Reading, want: Range) -> Constraint:
    """`team-hcp 25+`: our HCP and partner's."""
    return _less(HCP, want, reading.of(partner.hcp))


def team_sp(partner: Bounds, trump: str, reading: Reading, want: Range) -> Constraint:
    """`team-sp 25+`: our support points in `trump` and partner's strength.

    Partner's strength is read in whichever unit partner limited it: a raise
    promised support points, a rebid promised HCP. Measured in the other unit,
    either looks unlimited — an 11-15 HCP raise spans past 20 once shortness
    counts."""
    sp = partner.sp.of(trump)
    spread = partner.hcp if partner.hcp.hi - partner.hcp.lo < sp.hi - sp.lo else sp
    return _less(SupportPoints(trump), want, reading.of(spread))


def _less(metric: Metric, want: Range, known: int) -> Constraint:
    """`metric` within `want` once partner's `known` share is taken off. Where
    partner has the total covered already, that is no bound at all, and an empty
    one must not reach the export."""
    rng = want.shift(-known)
    if rng.min is None and rng.max is None:
        return Constraint.any()
    return bounding(Bound(metric, rng))


def team_count(partner: Bounds, which: Metric, want: Range) -> Constraint:
    """`team-aces` / `team-kings` as a bound on this hand: per count of its own,
    the count alone where that decides it, else the HCP range that does.

    Partner's count is a set, not a range — after "none or all four" it is 0 or
    4 — so this hand qualifies only if the total is in range whichever count
    partner can hold opposite it. What partner can hold is limited by the deck:
    four aces and four kings in all, and 12 HCP of queens and jacks between the
    two hands. That is what tells an 18-count with no ace, facing 15-17 that
    answered "none or all four", that partner has all four. Treating a count as
    possible when it is not only makes the rule stricter, never wrongly looser.

    A hand opposite which partner can hold nothing — the two together are more
    than the deck — never occurs, so whether it qualifies does not matter: it is
    grouped either way, whichever gives the simplest bound. Almost always that
    is a count alone (`aces 4`, `aces 2+`); an HCP range appears only where the
    deck decides it, as for the asker with no ace.
    """
    other = KINGS if which == ACES else ACES

    def hcp(own: int, oth: int, qj: int) -> int:
        aces, kings = (own, oth) if which == ACES else (oth, own)
        return Rank.ACE.hcp * aces + Rank.KING.hcp * kings + qj

    pure: list[int] = []  # own counts that qualify whatever the rest of the hand
    never: list[int] = []  # own counts no deal has opposite partner here
    split: list[Term] = []
    for own in range(PER_RANK + 1):
        cells: dict[tuple[int, int], bool | None] = {}
        for oth in range(PER_RANK + 1):
            aces, kings = (own, oth) if which == ACES else (oth, own)
            for qj in range(QJ_HCP + 1):
                cells[(oth, qj)] = _verdict(aces, kings, qj, partner, which, want)
        yes = [c for c, v in cells.items() if v]
        no = [c for c, v in cells.items() if v is False]
        if not yes and not no:
            never.append(own)
            continue
        if not no:
            pure.append(own)
            continue
        if not yes:
            continue
        # One HCP range for every holding of the other honour, if one separates.
        lo = min(hcp(own, *c) for c in yes)
        hi = max(hcp(own, *c) for c in yes)
        if not any(lo <= hcp(own, *c) <= hi for c in no):
            split.append(Term((Bound(HCP, _open(lo, hi)), Bound(which, Range(own, own)))))
            continue
        # Else one HCP bound per count of the other honour, consecutive counts
        # with the same bound merged: `aces 1+, kings 0`, not four terms.
        by_hcp: dict[Range | None, list[int]] = {}
        for oth in range(PER_RANK + 1):
            y = [hcp(own, oth, qj) for qj in range(QJ_HCP + 1) if cells[(oth, qj)]]
            n = [hcp(own, oth, qj) for qj in range(QJ_HCP + 1) if cells[(oth, qj)] is False]
            if not y:
                continue
            if not n:
                by_hcp.setdefault(None, []).append(oth)
            elif not any(min(y) <= h <= max(y) for h in n):
                by_hcp.setdefault(_open(min(y), max(y)), []).append(oth)
            else:
                split += [
                    Term(
                        (
                            Bound(HCP, Range(h, h)),
                            Bound(which, Range(own, own)),
                            Bound(other, Range(oth, oth)),
                        )
                    )
                    for h in y
                ]
        for rng, others in by_hcp.items():
            for run in _runs(others):
                bounds = (Bound(which, Range(own, own)), Bound(other, run))
                split.append(Term(bounds if rng is None else (Bound(HCP, rng), *bounds)))
    # A count no deal has here is only joined to a neighbouring run, where it
    # shortens the bound ("3+" rather than "3"); on its own it is left out.
    joined = set(pure)
    for n in sorted(never):
        if n - 1 in joined:
            joined.add(n)
    for n in sorted(never, reverse=True):
        if n + 1 in joined:
            joined.add(n)
    terms = [Term((Bound(which, r),)) for r in _runs(sorted(joined))] + split
    if not terms:
        return Constraint.never()
    if terms == [Term((Bound(which, Range(0, PER_RANK)),))]:
        return Constraint.any()
    return Constraint(tuple(terms))


def _verdict(
    aces: int, kings: int, qj: int, partner: Bounds, which: Metric, want: Range
) -> bool | None:
    """Does the partnership's count of `which` land in `want`, whichever holding
    partner can have opposite this hand — `aces`, `kings`, and `qj` HCP of
    queens and jacks? None when partner can hold nothing opposite it."""
    totals = {
        (aces + pa) if which == ACES else (kings + pk)
        for pa, pk, floor in partner.qj_floors
        if aces + pa <= PER_RANK and kings + pk <= PER_RANK and qj + floor <= QJ_HCP
    }
    if not totals:
        return None
    return all(want.contains(t) for t in totals)


def _open(lo: int, hi: int) -> Range:
    """An HCP range, its floor dropped at zero."""
    return Range(lo or None, hi)


def _runs(counts: list[int]) -> list[Range]:
    """Consecutive counts as ranges, open at none and at all four: [2, 3, 4] is
    2+, [4] is 4."""
    out: list[Range] = []
    for n in counts:
        if out and out[-1].max == n - 1:
            out[-1] = Range(out[-1].min, n)
        else:
            out.append(Range(n, n))
    return [
        r if r.min == r.max else Range(r.min or None, None if r.max == PER_RANK else r.max)
        for r in out
    ]
