"""Parser for the constraint mini-language: the notation an author types to the
right of a call, `hcp 15-17, balanced | hcp 20-21`, into a `Constraint`.

`,` is AND, `|` is OR and binds loosest, parentheses group. A metric is written
with one of its words (`Metric.words`) and a range; a suit's length with the
suit's letter (`H 5+`); a comparison of two suits as `H>S`; a note as quoted
text. A partnership total (`team-hcp 25+`) is resolved against what partner is
known to hold, into a plain bound on this hand (`hands/team.py`).
"""

from __future__ import annotations

import re
from dataclasses import dataclass
from enum import StrEnum
from typing import NamedTuple

from bidc.core.hands.constraints.bound import Bound
from bidc.core.hands.constraints.constraint import Constraint, bounding
from bidc.core.hands.constraints.longer import Longer
from bidc.core.hands.constraints.note import Note
from bidc.core.hands.constraints.range import Range
from bidc.core.hands.constraints.term import Term
from bidc.core.hands.metrics import ACES, KINGS, Argument, Length, metric_named, metric_words
from bidc.core.hands.models import Bounds
from bidc.core.hands.team import Reading, team_count, team_hcp, team_length, team_sp
from bridgetypes.suits import Suit

from .errors import Loc, SourceError


class TokenKind(StrEnum):
    STRING = "string"
    OP = "op"
    CMP = "cmp"
    WORD = "word"
    NUM = "num"
    PLUS = "plus"
    DASH = "dash"


class Token(NamedTuple):
    kind: TokenKind
    text: str


_TOKEN = re.compile(
    r"""
      (?P<string>"[^"]*")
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


def tokenize(text: str, loc: Loc | None) -> list[Token]:
    toks: list[Token] = []
    i = 0
    while i < len(text):
        if text[i].isspace():
            i += 1
            continue
        m = _TOKEN.match(text, i)
        if not m:
            raise SourceError(loc, f"unexpected character {text[i]!r} in constraint")
        assert m.lastgroup is not None  # every alternative of _TOKEN is a named group
        toks.append(Token(TokenKind(m.lastgroup), m.group()))
        i = m.end()
    return toks


class _Parser:
    def __init__(self, toks: list[Token], env: Env, loc: Loc | None) -> None:
        self.toks = toks
        self.i = 0
        self.env = env
        self.loc = loc

    # -- token helpers --

    def peek(self, ahead: int = 0) -> Token | None:
        i = self.i + ahead
        return self.toks[i] if i < len(self.toks) else None

    def take(self) -> Token:
        t = self.peek()
        if t is None:
            raise SourceError(self.loc, "constraint ended unexpectedly")
        self.i += 1
        return t

    def eat(self, text: str) -> bool:
        t = self.peek()
        if t and t.text == text:
            self.i += 1
            return True
        return False

    # -- grammar --

    def parse(self) -> Constraint:
        c = self.disjunction()
        if (tok := self.peek()) is not None:
            raise SourceError(self.loc, f"trailing {tok.text!r} in constraint")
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

        tok = self.take()
        if tok.kind is TokenKind.STRING:
            return _note(tok.text)
        if tok.kind is not TokenKind.WORD:
            raise SourceError(self.loc, f"expected a metric name, got {tok.text!r}")
        word, low = tok.text, tok.text.lower()

        match low:
            case "any":
                return Constraint.any()
            case "never":
                return Constraint.never()
            case "note":
                t = self.take()
                if t.kind is not TokenKind.STRING:
                    raise SourceError(self.loc, 'note takes a quoted string: note "..."')
                return _note(t.text)

        metric = metric_named(low)
        if metric is not None:
            match metric.argument:
                case Argument.NONE:
                    suit = None
                case Argument.SUIT:
                    suit = self.suit(f"write {low} S 2+")
                case Argument.TRUMP:
                    suit = self.trump(low)
            return bounding(Bound(metric.named(suit), self.range()))

        if low.startswith("team"):
            return self.team(word, low)

        # Suit length, or a suit comparison. `H>S` compares two suits;
        # `H>=5` is a length bound. Disambiguated by what follows the operator.
        if word.upper() in Suit:
            return self.length_or_comparison(word.upper())

        # A named shorthand.
        if word in self.env.defs:
            return self.env.defs[word]
        if low in self.env.defs:
            return self.env.defs[low]

        raise SourceError(
            self.loc,
            f"unknown metric or shorthand {word!r}",
            f"metrics: {' '.join(metric_words())}, team-…, suit letters C D H S; "
            "declare shorthands with `def`",
        )

    def suit(self, hint: str) -> str:
        t = self.take()
        if t.text.upper() not in Suit:
            raise SourceError(self.loc, f"{t.text!r} is not a suit", hint)
        return t.text.upper()

    def trump(self, word: str) -> str:
        """The trump suit a metric is counted for: written in brackets, `sp(H)`,
        or else the rule set's."""
        if self.eat("("):
            trump = self.suit(f"write {word}(H)")
            if not self.eat(")"):
                raise SourceError(self.loc, f"missing ')' after {word}(")
            return trump
        if self.env.trump is None:
            raise SourceError(
                self.loc,
                f"{word} needs a trump suit",
                f"write {word}(H), or use it in a rule set that declares `trump`",
            )
        return self.env.trump

    def team(self, word: str, low: str) -> Constraint:
        """A partnership total, resolved against what partner has shown here:

        team-aces 4        no ace missing between the two hands
        team-hcp 25+       our HCP plus partner's minimum HCP
        team-sp 25+        our support points plus partner's minimum, in the trump suit
        …-max / …-mid      partner's maximum, or the median of their range,
                           instead of the minimum: could we have it, would we
        team S 9+          our spades plus partner's minimum spades
        """
        partner = self._partner(word)
        if low in ("team-aces", "team-kings"):
            return team_count(partner, ACES if low == "team-aces" else KINGS, self.range())
        if low == "team":
            suit = self.suit("write team S 9+")
            return team_length(partner, suit, self.range())
        base, _, end = low.removeprefix("team-").partition("-")
        if base not in ("hcp", "sp") or end not in tuple(Reading):
            raise SourceError(
                self.loc,
                f"unknown partnership total {word!r}",
                "team-aces, team-kings, team-hcp, team-sp, with -max or -mid; or team <suit>",
            )
        reading = Reading(end)
        if base == "hcp":
            return team_hcp(partner, reading, self.range())
        if self.env.trump is None:
            raise SourceError(
                self.loc, f"{word} needs a trump suit", "use it in a rule set that declares `trump`"
            )
        return team_sp(partner, self.env.trump, reading, self.range())

    def length_or_comparison(self, suit: str) -> Constraint:
        op, nxt = self.peek(), self.peek(1)
        if op and op.kind is TokenKind.CMP and nxt and nxt.kind is TokenKind.WORD:
            self.take()
            other = self.suit("compare two suits (H>S) or bound a length (H>=5)")
            a, b = (suit, other) if op.text in (">", ">=") else (other, suit)
            return Constraint.of(Term(longer=(Longer(a, b, or_equal=op.text in (">=", "<=")),)))
        return bounding(Bound(Length(suit), self.range()))

    def _partner(self, word: str) -> Bounds:
        if self.env.partner is None:
            raise SourceError(
                self.loc,
                f"{word} needs a position to read partner's hand from",
                "use it in a call rule, not in a `def` or a `domain`",
            )
        return self.env.partner

    def range(self) -> Range:
        """Parse `13+`, `13-15`, `<=10`, `>=13`, `<10`, `>12`, or `15`."""
        t = self.peek()
        if t is None:
            raise SourceError(self.loc, "expected a range")

        if t.kind is TokenKind.CMP:
            self.take()
            n = self.number()
            match t.text:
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
        if t.kind is not TokenKind.NUM:
            raise SourceError(self.loc, f"expected a number, got {t.text!r}")
        return int(t.text)


def _note(quoted: str) -> Constraint:
    return Constraint.of(Term(notes=(Note(quoted.strip('"')),)))


def parse_constraint(text: str, env: Env, loc: Loc | None = None) -> Constraint:
    text = text.strip()
    if not text:
        return Constraint.any()
    return _Parser(tokenize(text, loc), env, loc).parse()
