"""Parsing `.play` source into a `Strategy`.

A strategy is a header, the agreements it plays (`plays`), named expressions
(`def`), and situations (`on`), each holding rules in priority order. A rule names the cards it would play, and
optionally how to choose among them and when it applies:

    strategy basic
      name Basic
      visibility seat

    def contest   not partner-winning, any legal winning

    on second-hand
      play lowest legal in led winning when contest, any led-card honours
        why Cover an honour with an honour.
      play lowest legal else
        why Second hand low.

Expressions are built from the facts in `facts.py`, and come in four kinds:

- cards    `legal`, `hand in led`, `lowest legal winning`, `4th highest hand in longest`,
           `earliest led-by partner`
- suits    `led`, `trumps`, `longest-side`, `suit-of it`
- numbers  `count hand in led`, `tricks-for-us + 1`, `rank highest trick`
- tests    `partner-winning`, `any legal winning`, `count hand in trumps >= 2`, `not x`

Every expression is parsed to the JSON form the runtime evaluates, so what
`strategy.json` holds is exactly what was written, with `def`s expanded.
"""

from __future__ import annotations

import re
from collections.abc import Callable
from dataclasses import dataclass, field
from typing import Literal, overload

from . import facts
from .compiled import CardsExpr, Expr, ExprKind, NumberExpr, SuitExpr, Term, TestExpr
from .engine import Visibility
from .facts import On, merged
from .lines import Loc, Node, SourceError

#: What each `on` clause constrains. Clauses combine with commas; the more
#: attributes a situation constrains, the more specific it is.
CLAUSES: dict[str, On] = {
    "any": On(),
    "declarer": On(role="declarer"),
    "defender": On(role="defender"),
    "leading": On(position=1),
    "second-hand": On(position=2),
    "third-hand": On(position=3),
    "fourth-hand": On(position=4),
    "trumps": On(denom="trumps"),
    "notrump": On(denom="notrump"),
    "opening-lead": On(role="defender", position=1, opening=True),
}


@dataclass(slots=True)
class LookAhead:
    #: The strategy every seat plays on the imagined table.
    strategy: str
    #: Tricks to play beyond the current one; None plays to the end of the hand.
    tricks: int | None


@dataclass(slots=True)
class Rule:
    cards: CardsExpr
    loc: Loc
    #: `maximizing` or `minimizing`, with the number each card is judged by.
    direction: str = ""
    measure: NumberExpr | None = None
    when: TestExpr | None = None
    #: Percent of the times the rule applies that it is followed.
    chance: int | None = None
    is_else: bool = False
    why: str = ""
    look_ahead: LookAhead | None = None
    #: How many deals of the unseen cards to imagine.
    deals: int | None = None

    @property
    def always(self) -> bool:
        """Does this rule produce a card at every turn it is consulted?"""
        return self.when is None and self.chance is None and total(self.cards)


def total(cards: CardsExpr) -> bool:
    """Does this set always hold a legal card? Only `legal` and `hand` (which
    holds every legal card), and the highest or lowest of either."""
    if "set" in cards:
        return cards["set"] in ("legal", "hand")
    if "pick" in cards:
        return cards["pick"] in facts.RANKED_PICKS and cards["n"] == 1 and total(cards["of"])
    return False


@dataclass(slots=True)
class Situation:
    on: On
    text: str
    loc: Loc
    #: The `on` as written, for a strategy that inherits it to read again with
    #: its own `def`s.
    node: Node
    rules: list[Rule] = field(default_factory=list)

    @property
    def specificity(self) -> int:
        return len(self.on)

    @property
    def key(self) -> frozenset:
        return frozenset(self.on.items())


@dataclass(slots=True)
class Strategy:
    id: str
    loc: Loc
    name: str = ""
    summary: str = ""
    extends: str = ""
    #: None when the source leaves it to the default or to the parent.
    visibility: Visibility | None = None
    #: Every `def` this strategy can use, its parent's included, unparsed.
    defs: dict[str, Node] = field(default_factory=dict)
    #: The agreements it plays, its parent's included, each with the
    #: convention chosen for it.
    plays: dict[str, str] = field(default_factory=dict)
    #: The terms of those conventions, as they define them: (kind, expression).
    terms: dict[str, Term] = field(default_factory=dict)
    situations: list[Situation] = field(default_factory=list)


# --- strategies --------------------------------------------------------------


def def_parts(n: Node) -> tuple[str, str]:
    """The name and body of a `def <name> <body>`."""
    parts = n.rest.split(maxsplit=1)
    if len(parts) < 2:
        raise n.error("expected `def <name> <expression>`")
    return parts[0], parts[1]


def plays(n: Node) -> list[str]:
    """The agreements a `plays <agreement>, ...` names."""
    if n.children:
        raise n.children[0].error("`plays` takes no indented lines")
    names = [part.strip() for part in n.rest.split(",")]
    if not all(names):
        raise n.error("expected `plays <agreement>, ...`")
    return names


def parse_strategy(
    forests: list[list[Node]],
    inherited: dict[str, Node] | None = None,
    terms: dict[str, Term] | None = None,
) -> Strategy:
    """One strategy from the node forests of all of its files.

    `inherited` holds the parent's `def`s, which its own replace. `terms` are
    those of the conventions its partnership plays, which it uses and does not
    define. `plays` declarations are read by whoever supplies `terms`.
    """
    nodes = [n for forest in forests for n in forest]
    headers = [n for n in nodes if n.head == "strategy"]
    if not headers:
        raise SourceError(None, "no `strategy` declaration", "start a file with `strategy <id>`")
    if len(headers) > 1:
        raise headers[1].error("a strategy is declared once", f"first at {headers[0].loc}")
    strategy = _header(headers[0])

    terms = terms or {}
    own: dict[str, Node] = {}
    for n in nodes:
        if n.head != "def":
            continue
        name, _ = def_parts(n)
        if name in own:
            raise n.error(f"{name!r} is defined twice", f"first at {own[name].loc}")
        if name in terms:
            raise n.error(
                f"{name!r} is a term of an agreement this strategy plays",
                "the partnership's convention defines it; name this one differently",
            )
        own[name] = n
    strategy.defs = {**(inherited or {}), **own}
    strategy.terms = terms
    defs = Defs(strategy.defs, terms)
    for name in own:
        defs.get(name)  # every def is checked, used or not

    seen: dict[frozenset, Situation] = {}
    for n in nodes:
        if n.head in ("strategy", "def", "plays"):
            continue
        if n.head != "on":
            raise n.error(
                f"unknown declaration {n.head!r}", "expected `strategy`, `plays`, `def` or `on`"
            )
        sit = parse_situation(n, defs)
        if sit.key in seen:
            raise n.error(
                f"`on {sit.text}` describes the same situation as {seen[sit.key].loc}",
                "merge the two",
            )
        seen[sit.key] = sit
        strategy.situations.append(sit)
    return strategy


def _header(n: Node) -> Strategy:
    if not n.rest or len(n.rest.split()) != 1:
        raise n.error("expected `strategy <id>`")
    s = Strategy(id=n.rest, loc=n.loc)
    for c in n.children:
        if c.head in ("name", "summary", "extends") and not c.rest:
            raise c.error(f"`{c.head}` needs a value")
        if c.head == "name":
            s.name = c.rest
        elif c.head == "summary":
            s.summary = c.rest
        elif c.head == "extends":
            s.extends = c.rest
        elif c.head == "visibility":
            try:
                s.visibility = Visibility(c.rest)
            except ValueError:
                raise c.error(f"unknown visibility {c.rest!r}", "`seat` or `all`") from None
        else:
            raise c.error(
                f"unknown attribute {c.head!r}", "expected name, summary, extends or visibility"
            )
    return s


def parse_situation(n: Node, defs: Defs) -> Situation:
    on = On()
    for clause in (c.strip() for c in n.rest.split(",")):
        if clause not in CLAUSES:
            raise n.error(f"unknown situation {clause!r}", f"situations: {', '.join(CLAUSES)}")
        both = merged(on, CLAUSES[clause])
        if both is None:
            raise n.error(f"`{clause}` contradicts an earlier clause of `on {n.rest}`")
        on = both
    sit = Situation(on, n.rest, n.loc, n)
    for c in n.children:
        sit.rules.append(_rule(c, defs))
    if not sit.rules:
        raise n.error(f"`on {n.rest}` has no rules")
    return sit


# --- rules -------------------------------------------------------------------


def _rule(n: Node, defs: Defs) -> Rule:
    if n.head != "play":
        raise n.error(f"unknown rule {n.head!r}", "expected `play <cards>`")
    p = Parser(tokenize(n.rest), defs, n)
    rule = Rule(cards=p.cards(), loc=n.loc)
    while not p.done():
        word = p.take()
        if word in ("maximizing", "minimizing") and not rule.direction:
            rule.direction = word
            p.allow_it = True
            rule.measure = p.number()
            p.allow_it = False
        elif word == "when" and rule.when is None:
            rule.when = p.condition()
        elif word == "chance" and rule.chance is None:
            m = re.fullmatch(r"(\d+)%", p.take() if not p.done() else "")
            if not m or not 0 < int(m[1]) < 100:
                raise n.error("`chance` takes a percentage between 0% and 100%, such as `60%`")
            rule.chance = int(m[1])
        elif word == "else" and not rule.is_else:
            rule.is_else = True
        else:
            raise n.error(
                f"unexpected {word!r}",
                "after the cards: maximizing, minimizing, when, chance, else",
            )
    if rule.is_else and not rule.always:
        raise n.error(
            "`else` must always produce a card",
            "play from `legal` or `hand`, or the highest or lowest of either, "
            "with no `when` or `chance`",
        )

    for c in n.children:
        if c.head == "why" and c.rest:
            rule.why = c.rest
        elif c.head == "looking":
            rule.look_ahead = _look_ahead(c)
        elif c.head == "imagining":
            m = re.fullmatch(r"(\d+) deals?", c.rest)
            if not m or not 1 <= int(m[1]) <= 1000:
                raise c.error("expected `imagining <n> deals`, n from 1 to 1000")
            rule.deals = int(m[1])
        else:
            raise c.error(
                f"unknown rule attribute {c.head!r}",
                "a rule's attributes are `why`, `looking ... ahead with` and `imagining <n> deals`",
            )
    if rule.look_ahead and not rule.direction:
        raise n.error("looking ahead needs `maximizing` or `minimizing` to judge where it leads")
    if rule.deals and not rule.look_ahead:
        raise n.error("imagining deals needs a look-ahead to play them out")
    return rule


def _look_ahead(n: Node) -> LookAhead:
    m = re.fullmatch(r"ahead with ([\w-]+)", n.rest)
    if m:
        return LookAhead(m[1], None)
    m = re.fullmatch(r"(\d+) tricks? ahead with ([\w-]+)", n.rest)
    if m:
        return LookAhead(m[2], int(m[1]))
    raise n.error(
        "expected `looking ahead with <strategy>` or `looking <n> tricks ahead with <strategy>`"
    )


# --- expressions -------------------------------------------------------------


def tokenize(text: str) -> list[str]:
    return re.findall(r"[(),]|[^\s(),]+", text)


ORDINAL = re.compile(r"(\d+)(st|nd|rd|th)")


class CycleError(SourceError):
    """A `def` that refers to itself, directly or through others."""


class Defs:
    """The `def`s in scope, each parsed on first use, and `terms` already read."""

    def __init__(self, nodes: dict[str, Node], terms: dict[str, Term] | None = None) -> None:
        self.nodes = nodes
        self.done: dict[str, Term] = dict(terms or {})
        self.parsing: list[str] = []

    def __contains__(self, name: str) -> bool:
        return name in self.nodes or name in self.done

    def get(self, name: str) -> Term:
        """(kind, expression). A body is read as a test if it can be, then a
        number, then cards."""
        if name in self.done:
            return self.done[name]
        n = self.nodes[name]
        if name in self.parsing:
            raise CycleError(n.loc, f"`def {name}` refers to itself")
        body = def_parts(n)[1]
        self.parsing.append(name)
        try:
            for read in READINGS:
                p = Parser(tokenize(body), self, n)
                try:
                    term = read(p)
                except CycleError:
                    raise
                except SourceError:
                    continue
                if p.done():
                    self.done[name] = term
                    return term
            raise n.error(f"cannot read `{body}` as a test, a number or a set of cards")
        finally:
            self.parsing.pop()


class Parser:
    """Recursive descent over one line's tokens, producing JSON expressions."""

    def __init__(self, tokens: list[str], defs: Defs, node: Node) -> None:
        self.tokens = tokens
        self.i = 0
        self.defs = defs
        self.node = node
        #: True while reading the number after `maximizing`, where `it` is the
        #: card being judged.
        self.allow_it = False

    def done(self) -> bool:
        return self.i >= len(self.tokens)

    def peek(self, k: int = 0) -> str:
        return self.tokens[self.i + k] if self.i + k < len(self.tokens) else ""

    def take(self) -> str:
        if self.done():
            raise self.error("the line ends too soon")
        self.i += 1
        return self.tokens[self.i - 1]

    def expect(self, word: str) -> None:
        if self.take() != word:
            raise self.error(f"expected {word!r}")

    def error(self, message: str, hint: str = "") -> SourceError:
        return self.node.error(message, hint)

    @overload
    def _def(self, kind: Literal[ExprKind.CARDS]) -> CardsExpr | None: ...
    @overload
    def _def(self, kind: Literal[ExprKind.NUMBER]) -> NumberExpr | None: ...
    @overload
    def _def(self, kind: Literal[ExprKind.TEST]) -> TestExpr | None: ...
    def _def(self, kind: ExprKind) -> Expr | None:
        """The `def` or term of this kind the next word names, taken."""
        word = self.peek()
        if word in self.defs and self.defs.get(word)[0] is kind:
            self.i += 1
            return self.defs.get(word)[1]
        return None

    # --- cards

    def cards(self) -> CardsExpr:
        word = self.peek()
        if word in facts.PICKS:
            self.i += 1
            return {"pick": word, "n": 1, "of": self.cards()}
        m = ORDINAL.fullmatch(word)
        if m and self.peek(1) in facts.PICKS:
            self.i += 2
            return {"pick": self.tokens[self.i - 1], "n": int(m[1]), "of": self.cards()}
        out: CardsExpr = self.card_atom()
        while True:
            word = self.peek()
            if word == "in":
                self.i += 1
                out = {"in": self.suit(), "of": out}
            elif word == "not-in":
                self.i += 1
                out = {"not-in": self.suit(), "of": out}
            elif word == "above":
                self.i += 1
                out = {"above": self.card_atom(), "of": out}
            elif word == "below":
                self.i += 1
                out = {"below": self.card_atom(), "of": out}
            elif word == "except":
                self.i += 1
                out = {"except": self.card_atom(), "of": out}
            elif word in facts.PLAIN_FILTERS:
                self.i += 1
                out = {"filter": word, "of": out}
            elif word == "heading":
                self.i += 1
                n = self.take()
                if not n.isdigit() or int(n) < 2:
                    raise self.error(f"`{word}` takes a whole number of 2 or more")
                out = {"heading": int(n), "of": out}
            else:
                return out

    def card_atom(self) -> CardsExpr:
        word = self.peek()
        if word == "(":
            self.i += 1
            out = self.cards()
            self.expect(")")
            return out
        if word == "it":
            if not self.allow_it:
                raise self.error(
                    "`it` is the card being judged, so it belongs after `maximizing` or `minimizing`"
                )
            self.i += 1
            return {"set": "it"}
        if word in facts.SEAT_SETS:
            self.i += 1
            seat = self.take() if not self.done() else ""
            if seat not in facts.SEAT_WORDS:
                raise self.error(
                    f"`{word}` takes a seat, found {seat or 'the end of the line'!r}",
                    f"seats: {', '.join(facts.SEAT_WORDS)}",
                )
            return {"set": word, "seat": seat}
        if word in facts.SETS:
            self.i += 1
            return {"set": word}
        found = self._def(ExprKind.CARDS)
        if found is not None:
            return found
        raise self.error(
            f"expected a set of cards, found {word or 'the end of the line'!r}",
            f"sets: {', '.join([*facts.SETS, *(f'{w} <seat>' for w in facts.SEAT_SETS)])}, "
            "a `def`, or ( ... )",
        )

    def suit(self) -> SuitExpr:
        word = self.take()
        if word in facts.SUITS_NAMED:
            return {"suit": word}
        if word == "suit-of":
            return {"suit-of": self.card_atom()}
        raise self.error(
            f"expected a suit, found {word!r}",
            f"suits: {', '.join(facts.SUITS_NAMED)}, suit-of <cards>",
        )

    # --- numbers

    def number(self) -> NumberExpr:
        out: NumberExpr = self._term()
        while self.peek() in ("+", "-"):
            op = self.take()
            out = {"op": op, "args": [out, self._term()]}
        return out

    def _term(self) -> NumberExpr:
        out: NumberExpr = self._factor()
        while self.peek() == "*":
            self.take()
            out = {"op": "*", "args": [out, self._factor()]}
        return out

    def _factor(self) -> NumberExpr:
        word = self.peek()
        if word.isdigit():
            self.i += 1
            return {"num": int(word)}
        if word == "(":
            self.i += 1
            out = self.number()
            self.expect(")")
            return out
        if word == "count":
            self.i += 1
            return {"count": self.cards()}
        if word == "rank":
            self.i += 1
            return {"rank": self.cards()}
        if word in facts.NUMBERS:
            self.i += 1
            return {"number": word}
        found = self._def(ExprKind.NUMBER)
        if found is not None:
            return found
        raise self.error(
            f"expected a number, found {word or 'the end of the line'!r}",
            f"numbers: a whole number, count <cards>, rank <cards>, {', '.join(facts.NUMBERS)}",
        )

    # --- tests

    def condition(self) -> TestExpr:
        parts = [self._test()]
        while self.peek() == ",":
            self.take()
            parts.append(self._test())
        return parts[0] if len(parts) == 1 else {"and": parts}

    def _test(self) -> TestExpr:
        word = self.peek()
        if word == "not":
            self.i += 1
            return {"not": self._test()}
        if word == "any":
            self.i += 1
            return {"any": self.cards()}
        if word == "no":
            self.i += 1
            return {"no": self.cards()}
        if word in facts.CONDITIONS:
            self.i += 1
            return {"test": word}
        found = self._def(ExprKind.TEST)
        if found is not None:
            return found
        left = self.number()
        op = self.take() if not self.done() else ""
        if op not in facts.COMPARISONS:
            raise self.error(
                f"expected a comparison, found {op or 'the end of the line'!r}", "= != < <= > >="
            )
        return {"cmp": op, "args": [left, self.number()]}


#: The ways a `def` body is read, in the order they are tried.
READINGS: tuple[Callable[[Parser], Term], ...] = (
    lambda p: (ExprKind.TEST, p.condition()),
    lambda p: (ExprKind.NUMBER, p.number()),
    lambda p: (ExprKind.CARDS, p.cards()),
)
