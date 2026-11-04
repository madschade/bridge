"""Parser for the constraint mini-language: the notation an author types to the
right of a call. `,` is AND, `|` is OR and binds loosest, parentheses group.
"""

from __future__ import annotations

import re
from dataclasses import dataclass

from bidc.core.hands.constraints.bound import Bound
from bidc.core.hands.constraints.constraint import Constraint, bounding
from bidc.core.hands.constraints.longer import Longer
from bidc.core.hands.constraints.note import Note
from bidc.core.hands.constraints.range import Range
from bidc.core.hands.constraints.term import Term
from bidc.core.hands.honours import Ak, SideAk, Top
from bidc.core.hands.metrics import (
    ACES,
    DOUBLETONS,
    HCP,
    KINGS,
    RULE_OF_20,
    SHORTNESS,
    TOTAL_POINTS,
    Length,
    Metric,
    SupportPoints,
)
from bidc.core.hands.models import QJ_HCP, Bounds
from bridgetypes.deck import PER_RANK
from bridgetypes.ranks import Rank
from bridgetypes.suits import Suit

from .lines import Loc, SourceError

#: The words a constraint may bound a whole-hand metric with.
RANGE_METRICS: dict[str, Metric] = {
    "hcp": HCP,
    "tp": TOTAL_POINTS,
    "totalpoints": TOTAL_POINTS,
    "r20": RULE_OF_20,
    "ruleof20": RULE_OF_20,
    "short": SHORTNESS,
    "shortness": SHORTNESS,
    "doubletons": DOUBLETONS,
    "aces": ACES,
    "kings": KINGS,
}

TOKEN = re.compile(
    r"""
      (?P<str>"[^"]*")
    | (?P<op>[(),|])
    | (?P<cmp>>=|<=|>|<)
    | (?P<word>[A-Za-z_][A-Za-z0-9_-]*)
    | (?P<num>\d+)
    | (?P<plus>\+)
    | (?P<dash>-)
    """,
    re.VERBOSE,
)


@dataclass(slots=True)
class Env:
    """Parse-time context: named shorthands and the implicit trump."""

    defs: dict[str, Constraint]
    trump: str | None = None
    #: What partner is known to hold at this position, for the `team-` metrics.
    #: None where there is no position: a `def`, a set's `domain`.
    partner: Bounds | None = None


def tokenize(text: str, loc: Loc | None) -> list[tuple[str, str]]:
    toks: list[tuple[str, str]] = []
    i = 0
    while i < len(text):
        if text[i].isspace():
            i += 1
            continue
        m = TOKEN.match(text, i)
        if not m:
            raise SourceError(loc, f"unexpected character {text[i]!r} in constraint")
        kind = m.lastgroup
        assert kind is not None  # every alternative of TOKEN is a named group
        toks.append((kind, m.group()))
        i = m.end()
    return toks


class _Parser:
    def __init__(self, toks: list[tuple[str, str]], env: Env, loc: Loc | None) -> None:
        self.toks = toks
        self.i = 0
        self.env = env
        self.loc = loc

    # -- token helpers --

    def peek(self) -> tuple[str, str] | None:
        return self.toks[self.i] if self.i < len(self.toks) else None

    def take(self) -> tuple[str, str]:
        t = self.peek()
        if t is None:
            raise SourceError(self.loc, "constraint ended unexpectedly")
        self.i += 1
        return t

    def eat(self, value: str) -> bool:
        t = self.peek()
        if t and t[1] == value:
            self.i += 1
            return True
        return False

    def at_end(self) -> bool:
        return self.i >= len(self.toks)

    # -- grammar --

    def parse(self) -> Constraint:
        c = self.disjunction()
        if (tok := self.peek()) is not None:
            raise SourceError(self.loc, f"trailing {tok[1]!r} in constraint")
        return c

    def disjunction(self) -> Constraint:
        out = self.conjunction()
        while self.eat("|"):
            out = out.disjoin(self.conjunction())
        return out

    def conjunction(self) -> Constraint:
        out = self.atom()
        while self.eat(","):
            out = out.conjoin(self.atom())
        return out

    def atom(self) -> Constraint:
        if self.eat("("):
            inner = self.disjunction()
            if not self.eat(")"):
                raise SourceError(self.loc, "missing ')' in constraint")
            return inner

        kind, value = self.take()

        if kind == "str":
            return Constraint.of(Term(notes=(Note(value.strip('"')),)))

        if kind != "word":
            raise SourceError(self.loc, f"expected a metric name, got {value!r}")

        low = value.lower()

        if low == "any":
            return Constraint.any()
        if low == "never":
            return Constraint.never()

        if low == "note":
            t = self.take()
            if t[0] != "str":
                raise SourceError(self.loc, 'note takes a quoted string: note "..."')
            return Constraint.of(Term(notes=(Note(t[1].strip('"')),)))

        # Support points, optionally with an explicit trump: sp(H) 6-9
        if low in {"sp", "supportpoints"}:
            trump = self.env.trump
            if self.eat("("):
                t = self.take()
                trump = t[1].upper()
                if trump not in Suit:
                    raise SourceError(self.loc, f"{trump!r} is not a suit")
                if not self.eat(")"):
                    raise SourceError(self.loc, "missing ')' after sp(")
            if trump is None:
                raise SourceError(
                    self.loc,
                    "sp needs a trump suit",
                    "write sp(H), or use sp inside a ladder that declares a trump",
                )
            return bounding(Bound(SupportPoints(trump), self.range()))

        if low in RANGE_METRICS:
            return bounding(Bound(RANGE_METRICS[low], self.range()))

        # Where the honours are. `top S 2+`: two or more of the spade ace, king
        # and queen. `ak H 1+`: the heart ace or king (a control, a feature).
        # `side-ak 0`: no ace or king outside the trump suit.
        if low in ("top", "ak"):
            t = self.take()
            suit = t[1].upper()
            if suit not in Suit:
                raise SourceError(self.loc, f"{t[1]!r} is not a suit", f"write {low} S 2+")
            placed = Top(suit) if low == "top" else Ak(suit)
            return bounding(Bound(placed, self.range()))
        if low == "side-ak":
            trump = self.env.trump
            if trump is None:
                raise SourceError(
                    self.loc,
                    "side-ak needs a trump suit",
                    "use it in a rule set that declares `trump`",
                )
            return bounding(Bound(SideAk(trump), self.range()))

        # Aces or kings between the two hands: `team-aces 4` is "no ace missing".
        # Resolved, like the totals below, into a bound on this hand.
        #
        # Partner's count is a set, not a range — after "none or all four" it is
        # 0 or 4 — so this hand qualifies only if the total is in range whichever
        # count partner can hold opposite it. What partner can hold is limited by
        # the deck: four aces and four kings in all, and 12 HCP of queens and
        # jacks between the two hands. That is what tells an 18-count with no
        # ace, facing 15-17 that answered "none or all four", that partner has
        # all four. Treating a count as possible when it is not only makes the
        # rule stricter, never wrongly looser.
        #
        # A hand opposite which partner can hold nothing — the two together are
        # more than the deck — never occurs, so whether it qualifies does not
        # matter: it is grouped either way, whichever gives the simplest bound.
        # Almost always that is a count alone (`aces 4`, `aces 2+`); an HCP range
        # appears only where the deck decides it, as for the asker with no ace.
        if low in ("team-aces", "team-kings"):
            partner = self._partner(value)
            which = ACES if low == "team-aces" else KINGS
            return _team_count(partner, which, self.range())

        # Partnership totals. Resolved here,        # Partnership totals. Resolved here, against what partner has shown at
        # this position, into a plain bound on this hand — so nothing new reaches
        # the export or the matcher, and the rule proved is the rule shipped.
        #   team-hcp 25+      our HCP plus partner's minimum HCP
        #   team-sp 25+       our support points plus partner's minimum support
        #                     points, both in the trump suit
        #   …-max / …-mid     partner's maximum, or the median of their range,
        #                     instead of the minimum: could we have it, would we
        #   team S 9+         our spades plus partner's minimum spades
        if low == "team" or low.startswith(("team-hcp", "team-sp")):
            partner = self._partner(value)
            if low == "team":
                suit = self.take()[1].upper()
                if suit not in Suit:
                    raise SourceError(self.loc, f"{suit!r} is not a suit", "write team S 9+")
                rng = self.range().shift(-partner.min_length.of(suit))
                term = Term((Bound(Length(suit), rng),))
            else:
                base, _, which = low.removeprefix("team-").partition("-")
                if base not in {"hcp", "sp"} or which not in {"", "max", "mid"}:
                    raise SourceError(
                        self.loc,
                        f"unknown partnership total {value!r}",
                        "team-hcp, team-sp, with -max or -mid; or team <suit>",
                    )
                trump = self.env.trump
                if base == "hcp":
                    lo, hi, mid = partner.min_hcp, partner.max_hcp, partner.mid_hcp
                else:
                    if trump is None:
                        raise SourceError(
                            self.loc,
                            f"{value} needs a trump suit",
                            "use it in a rule set that declares `trump`",
                        )
                    # Partner's strength in whichever unit partner limited it:
                    # a raise promised support points, a rebid promised HCP.
                    # Measured in the other unit, either looks unlimited — an
                    # 11-15 HCP raise spans past 20 once shortness counts.
                    lo, hi, mid = partner.sp.of(trump)
                    if partner.max_hcp - partner.min_hcp < hi - lo:
                        lo, hi, mid = partner.min_hcp, partner.max_hcp, partner.mid_hcp
                known = {"": lo, "max": hi, "mid": mid}[which]
                rng = self.range().shift(-known)
                if base == "hcp":
                    term = Term((Bound(HCP, rng),))
                else:
                    assert trump is not None  # refused above when missing
                    term = Term((Bound(SupportPoints(trump), rng),))
            # Partner may already have the total covered: then this is no bound
            # at all, and an empty one must not reach the export.
            if rng.min is None and rng.max is None:
                return Constraint.any()
            return Constraint.of(term)

        # Suit length, or a suit comparison. `H>S` compares two suits;
        # `H>=5` is a length bound. Disambiguated by what follows the operator.
        suit = value.upper()
        if suit in Suit:
            t = self.peek()
            nxt = self.toks[self.i + 1] if self.i + 1 < len(self.toks) else None
            if t and t[0] == "cmp" and nxt and nxt[0] == "word":
                self.take()
                other = self.take()[1].upper()
                if other not in Suit:
                    raise SourceError(
                        self.loc,
                        f"{other!r} is not a suit",
                        "compare two suits (H>S) or bound a length (H>=5)",
                    )
                a, b = (suit, other) if t[1] in (">", ">=") else (other, suit)
                return Constraint.of(Term(longer=(Longer(a, b, or_equal=t[1] in (">=", "<=")),)))
            return bounding(Bound(Length(suit), self.range()))

        # A named shorthand.
        if value in self.env.defs:
            return self.env.defs[value]
        if low in self.env.defs:
            return self.env.defs[low]

        raise SourceError(
            self.loc,
            f"unknown metric or shorthand {value!r}",
            "metrics: hcp tp sp r20 short aces kings top ak side-ak, suit letters C D H S; "
            "declare shorthands with `def`",
        )

    def _partner(self, metric: str) -> Bounds:
        if self.env.partner is None:
            raise SourceError(
                self.loc,
                f"{metric} needs a position to read partner's hand from",
                "use it in a call rule, not in a `def` or a `domain`",
            )
        return self.env.partner

    def range(self) -> Range:
        """Parse `13+`, `13-15`, `<=10`, `>=13`, `<10`, `>12`, or `15`."""
        t = self.peek()
        if t is None:
            raise SourceError(self.loc, "expected a range")

        if t[0] == "cmp":
            self.take()
            n = self.number()
            match t[1]:
                case "<=":
                    return Range(None, n)
                case "<":
                    return Range(None, n - 1)
                case ">=":
                    return Range(n, None)
                case _:
                    return Range(n + 1, None)

        lo = self.number()
        if self.eat("+"):
            return Range(lo, None)
        if self.eat("-"):
            return Range(lo, self.number())
        return Range(lo, lo)

    def number(self) -> int:
        t = self.take()
        if t[0] != "num":
            raise SourceError(self.loc, f"expected a number, got {t[1]!r}")
        return int(t[1])


def _verdict(
    aces: int, kings: int, qj: int, partner: Bounds, which: Metric, want: Range
) -> bool | None:
    """Does the partnership's count of `which` land in `want`, whichever holding
    partner can have opposite this hand — `aces`, `kings`, and `qj` HCP of
    queens and jacks? None when partner can hold nothing opposite it: the deck
    has four aces, four kings, and 12 HCP of queens and jacks."""
    totals = {
        (aces + pa) if which == ACES else (kings + pk)
        for pa, pk, floor in partner.qj_floors
        if aces + pa <= PER_RANK and kings + pk <= PER_RANK and qj + floor <= QJ_HCP
    }
    if not totals:
        return None
    return all(want.contains(t) for t in totals)


def _team_count(partner: Bounds, which: Metric, want: Range) -> Constraint:
    """`team-aces` / `team-kings` as a bound on this hand: per count of its own,
    the count alone where that decides it, else the HCP range that does."""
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
    if terms == [Term((Bound(which, Range(0, 4)),))]:
        return Constraint.any()
    return Constraint(tuple(terms))


def _open(lo: int, hi: int) -> Range:
    """An HCP range, its floor dropped at zero."""
    return Range(lo or None, hi)


def _runs(counts: list[int]) -> list[Range]:
    """Consecutive counts as ranges, open at 0 and 4: [2, 3, 4] is 2+, [4] is 4."""
    out: list[Range] = []
    for n in counts:
        if out and out[-1].max == n - 1:
            out[-1] = Range(out[-1].min, n)
        else:
            out.append(Range(n, n))
    return [
        r if r.min == r.max else Range(r.min or None, None if r.max == 4 else r.max) for r in out
    ]


def parse_constraint(text: str, env: Env, loc: Loc | None = None) -> Constraint:
    text = text.strip()
    if not text:
        return Constraint.any()
    return _Parser(tokenize(text, loc), env, loc).parse()
