"""Parser for the constraint mini-language: the notation an author types to the
right of a call. `,` is AND, `|` is OR and binds loosest, parentheses group.
"""

from __future__ import annotations

import re
from dataclasses import dataclass

from .constraints import Constraint, Longer, Range, Term
from .hands import SUITS, Bounds
from .lines import Loc, SourceError

#: Metrics that take a range.
RANGE_METRICS = {
    "hcp": "hcp",
    "tp": "total_points",
    "totalpoints": "total_points",
    "r20": "rule_of_20",
    "ruleof20": "rule_of_20",
    "short": "shortness",
    "shortness": "shortness",
    "doubletons": "doubletons",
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
        if not self.at_end():
            raise SourceError(self.loc, f"trailing {self.peek()[1]!r} in constraint")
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
            return Constraint.of(Term(notes=(value.strip('"'),)))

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
            return Constraint.of(Term(notes=(t[1].strip('"'),)))

        # Support points, optionally with an explicit trump: sp(H) 6-9
        if low in {"sp", "supportpoints"}:
            trump = self.env.trump
            if self.eat("("):
                t = self.take()
                trump = t[1].upper()
                if trump not in SUITS:
                    raise SourceError(self.loc, f"{trump!r} is not a suit")
                if not self.eat(")"):
                    raise SourceError(self.loc, "missing ')' after sp(")
            if trump is None:
                raise SourceError(
                    self.loc,
                    "sp needs a trump suit",
                    "write sp(H), or use sp inside a ladder that declares a trump",
                )
            return Constraint.of(Term(support_points=((trump, self.range()),)))

        if low in RANGE_METRICS:
            return Constraint.of(Term(**{RANGE_METRICS[low]: self.range()}))

        # Partnership totals. Resolved here, against what partner has shown at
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
                if suit not in SUITS:
                    raise SourceError(self.loc, f"{suit!r} is not a suit", "write team S 9+")
                rng = self.range().shift(-partner.length(suit))
                term = Term(length=((suit, rng),))
            else:
                base, _, which = low.removeprefix("team-").partition("-")
                if base not in {"hcp", "sp"} or which not in {"", "max", "mid"}:
                    raise SourceError(
                        self.loc,
                        f"unknown partnership total {value!r}",
                        "team-hcp, team-sp, with -max or -mid; or team <suit>",
                    )
                if base == "hcp":
                    lo, hi, mid = partner.min_hcp, partner.max_hcp, partner.mid_hcp
                else:
                    trump = self.env.trump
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
                    lo, hi = partner.sp_range(trump)
                    mid = partner.sp_mid(trump)
                    if partner.max_hcp - partner.min_hcp < hi - lo:
                        lo, hi, mid = partner.min_hcp, partner.max_hcp, partner.mid_hcp
                known = {"": lo, "max": hi, "mid": mid}[which]
                rng = self.range().shift(-known)
                term = (
                    Term(hcp=rng)
                    if base == "hcp"
                    else Term(support_points=((self.env.trump, rng),))
                )
            # Partner may already have the total covered: then this is no bound
            # at all, and an empty one must not reach the export.
            if rng.min is None and rng.max is None:
                return Constraint.any()
            return Constraint.of(term)

        # Suit length, or a suit comparison. `H>S` compares two suits;
        # `H>=5` is a length bound. Disambiguated by what follows the operator.
        suit = value.upper()
        if suit in SUITS:
            t = self.peek()
            nxt = self.toks[self.i + 1] if self.i + 1 < len(self.toks) else None
            if t and t[0] == "cmp" and nxt and nxt[0] == "word":
                self.take()
                other = self.take()[1].upper()
                if other not in SUITS:
                    raise SourceError(
                        self.loc,
                        f"{other!r} is not a suit",
                        "compare two suits (H>S) or bound a length (H>=5)",
                    )
                a, b = (suit, other) if t[1] in (">", ">=") else (other, suit)
                return Constraint.of(Term(longer=(Longer(a, b, or_equal=t[1] in (">=", "<=")),)))
            return Constraint.of(Term(length=((suit, self.range()),)))

        # A named shorthand.
        if value in self.env.defs:
            return self.env.defs[value]
        if low in self.env.defs:
            return self.env.defs[low]

        raise SourceError(
            self.loc,
            f"unknown metric or shorthand {value!r}",
            "metrics: hcp tp sp r20 short, suit letters C D H S; declare shorthands with `def`",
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


def parse_constraint(text: str, env: Env, loc: Loc | None = None) -> Constraint:
    text = text.strip()
    if not text:
        return Constraint.any()
    return _Parser(tokenize(text, loc), env, loc).parse()
