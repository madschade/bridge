"""The Python runtime: runs a compiled strategy, and plays hands with seats.

A `Bot` is a compiled strategy loaded into this runtime. At each turn it walks
the situations that apply, most specific first, and in each the rules in
order. A rule applies when its `when` holds and its `chance` comes up; it
yields the legal cards among those it names. The first rule that yields a card
decides:

- with `maximizing` or `minimizing`, every candidate is judged by the rule's
  number, and the best is played;
- otherwise any of the candidates is played.

Equal candidates are chosen between at random. Every random draw comes from
the `Rng` handed in, so a bot given the same view and seed always plays the
same card.

Judging with a look-ahead plays each candidate on an imagined table: the real
position if the strategy sees every hand, otherwise each of `deals` guesses at
the unseen cards. Every seat then plays on with the named strategy until the
look-ahead's last trick, and the number is read from that position, from the
judging player's side. Strategies chosen inside a look-ahead look no further
than it does.

A `Player` is anything that chooses a card from a view: a bot, a person,
another process. `play_out` asks the players in turn until the hand is over.
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass, field
from typing import Any, Protocol

from bridgetypes.cards import Card
from bridgetypes.seats import Seat
from bridgetypes.suits import Suit
from playc.core import facts
from playc.core.engine import Table, View, Visibility
from playc.core.facts import sample_deal, situation
from playc.core.rng import Rng
from playc.export.strategy import FORMAT

Expr = dict[str, Any]


class LoadError(ValueError):
    """A compiled strategy this runtime cannot run."""


@dataclass(frozen=True, slots=True)
class Decision:
    card: Card
    #: The rule that decided, as `file:line`, and its `why`.
    at: str
    why: str
    #: The legal cards the rule named.
    candidates: tuple[Card, ...]
    #: Each candidate's number, when the rule judged them.
    values: dict[Card, float] = field(default_factory=dict)


# --- expressions -------------------------------------------------------------


def cards(e: Expr, view: View, it: set[Card]) -> set[Card]:
    if "set" in e:
        name = e["set"]
        if name == "it":
            return set(it)
        if name in facts.SEAT_SETS:
            return facts.SEAT_SETS[name](view, facts.SEAT_WORDS[e["seat"]](view))
        return facts.SETS[name](view)
    of = cards(e["of"], view, it)
    if "pick" in e:
        return facts.picked(view, of, e["pick"], e["n"])
    if "in" in e:
        s = suit_of(e["in"], view, it)
        return {c for c in of if c.suit == s}
    if "not-in" in e:
        s = suit_of(e["not-in"], view, it)
        return {c for c in of if c.suit != s}
    if "above" in e:
        return facts.above(of, cards(e["above"], view, it))
    if "below" in e:
        return facts.below(of, cards(e["below"], view, it))
    if "except" in e:
        return of - cards(e["except"], view, it)
    if "filter" in e:
        return facts.PLAIN_FILTERS[e["filter"]](view, of)
    if "heading" in e:
        return facts.heading(of, e["heading"])
    raise LoadError(f"not a set of cards: {e}")


def suit_of(e: Expr, view: View, it: set[Card]) -> Suit | None:
    if "suit" in e:
        return facts.SUITS_NAMED[e["suit"]](view)
    found = cards(e["suit-of"], view, it)
    return max(found, key=lambda c: c.order).suit if found else None


def number(e: Expr, view: View, it: set[Card]) -> float:
    if "num" in e:
        return e["num"]
    if "count" in e:
        return len(cards(e["count"], view, it))
    if "rank" in e:
        found = cards(e["rank"], view, it)
        # 2 for a two up to 14 for an ace; 0 when there is no card.
        return max(c.rank.order + 2 for c in found) if found else 0
    if "number" in e:
        return facts.NUMBERS[e["number"]](view)
    a, b = (number(x, view, it) for x in e["args"])
    return {"+": a + b, "-": a - b, "*": a * b}[e["op"]]


def test(e: Expr, view: View, it: set[Card]) -> bool:
    if "and" in e:
        return all(test(x, view, it) for x in e["and"])
    if "not" in e:
        return not test(e["not"], view, it)
    if "any" in e:
        return bool(cards(e["any"], view, it))
    if "no" in e:
        return not cards(e["no"], view, it)
    if "test" in e:
        return facts.CONDITIONS[e["test"]](view)
    a, b = (number(x, view, it) for x in e["args"])
    return facts.COMPARISONS[e["cmp"]](a, b)


# --- bots --------------------------------------------------------------------


class Bot:
    def __init__(self, compiled: dict[str, Any]) -> None:
        if compiled.get("format") != FORMAT:
            raise LoadError(
                f"compiled format {compiled.get('format')}, this runtime reads {FORMAT}"
            )
        self.id: str = compiled["id"]
        self.compiled = compiled
        #: Every strategy this one can look ahead with, itself included.
        self.library: dict[str, dict[str, Any]] = {**compiled["library"], self.id: compiled}
        self.visibility = Visibility(compiled["visibility"])

    def choose(self, view: View, rng: Rng) -> Decision:
        return self._choose(self.id, view, rng, None, None)

    def _choose(
        self, sid: str, view: View, rng: Rng, horizon: int | None, table: Table | None
    ) -> Decision:
        """`horizon` is the number of cards played at which any look-ahead stops;
        `table` is the imagined table `view` was taken from, when there is one."""
        body = self.library[sid]
        if view.visibility is not Visibility(body["visibility"]):
            raise ValueError(
                f"{sid} plays from a {body['visibility']} view, given {view.visibility}"
            )
        cell = situation(view)
        legal = set(view.legal())
        for sit in body["situations"]:
            if any(cell[k] != v for k, v in sit["on"].items()):
                continue
            for rule in sit["rules"]:
                if "when" in rule and not test(rule["when"], view, set()):
                    continue
                if "chance" in rule and rng.below(100) >= rule["chance"]:
                    continue
                candidates = sorted(cards(rule["play"], view, set()) & legal, key=lambda c: c.order)
                if not candidates:
                    continue
                values: dict[Card, float] = {}
                pool = candidates
                direction = "maximizing" if "maximizing" in rule else "minimizing"
                if direction in rule:
                    values = {
                        c: self._judge(rule, direction, view, c, rng, horizon, table)
                        for c in candidates
                    }
                    target = (max if direction == "maximizing" else min)(values.values())
                    pool = [c for c in candidates if values[c] == target]
                card = pool[rng.below(len(pool))]
                return Decision(card, rule["at"], rule.get("why", ""), tuple(candidates), values)
        # The compiler proves every turn reaches a rule that always yields a card.
        raise AssertionError(f"{sid}: no rule produced a card")

    def _judge(
        self,
        rule: dict[str, Any],
        direction: str,
        view: View,
        card: Card,
        rng: Rng,
        horizon: int | None,
        table: Table | None,
    ) -> float:
        measure = rule[direction]
        ahead = rule.get("lookAhead")
        if ahead is None:
            return number(measure, view, {card})
        if "deals" in rule:
            worlds = [Table.at(view, sample_deal(view, rng)) for _ in range(rule["deals"])]
        else:
            worlds = [table if table is not None else Table.at(view)]
        total = 0.0
        for t in worlds:
            start = len(t.plays)
            # The end of the current trick, then as many more as the rule says.
            stop = start - len(t.current.cards) + 4
            stop = 52 if ahead["tricks"] is None else stop + 4 * ahead["tricks"]
            if horizon is not None:
                stop = min(stop, horizon)
            t.apply(card)
            sub = Visibility(self.library[ahead["with"]]["visibility"])
            while len(t.plays) < stop:
                seat_view = t.view(t.player, sub)
                t.apply(self._choose(ahead["with"], seat_view, rng, stop, t).card)
            total += number(measure, t.seen_by(view.player, view.to_play, Visibility.ALL), {card})
            while len(t.plays) > start:
                t.undo()
        return total / len(worlds)


# --- seats -------------------------------------------------------------------


class Player(Protocol):
    #: What this seat is shown when it is asked for a card.
    visibility: Visibility

    def choose(self, view: View) -> Card: ...


class BotPlayer:
    """A bot in a chair, drawing from its own generator."""

    def __init__(self, bot: Bot, rng: Rng) -> None:
        self.bot = bot
        self.rng = rng
        self.visibility = bot.visibility
        self.last: Decision | None = None

    def choose(self, view: View) -> Card:
        self.last = self.bot.choose(view, self.rng)
        return self.last.card


def play_out(table: Table, players: Mapping[Seat, Player]) -> Table:
    """Ask the player whose turn it is for a card until all 13 tricks are played.

    `players` is keyed by the seat that chooses; dummy's cards are chosen by
    declarer, so an entry for dummy is never asked.
    """
    while not table.done:
        player = players[table.player]
        table.apply(player.choose(table.view(table.player, player.visibility)))
    return table
