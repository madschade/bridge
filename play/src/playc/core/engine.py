"""The table: the laws of play, the true deal, and what each seat may see.

A `Table` is built from a deal, a contract and the cards played so far, and
nothing else, so its log (`to_log`) is the whole game state: replaying the log
rebuilds the table exactly. Strategies never see a `Table`; they see a `View`,
which the table builds for the player whose turn it is, holding only what that
player's `Visibility` allows.

A strategy that looks ahead plays on imagined tables: `Table.at` rebuilds one
from a view whose four hands are all known, and `undo` takes cards back.
"""

from __future__ import annotations

from collections.abc import Iterable
from dataclasses import dataclass, field
from enum import StrEnum
from typing import Any

from bridgetypes.cards import Card
from bridgetypes.deck import HAND_SIZE
from bridgetypes.seats import Seat
from bridgetypes.suits import Strain, Suit

from .cards import Deal, ordered


class Visibility(StrEnum):
    #: The player's own cards, dummy's once the opening lead is made, and every
    #: card played. What a human at the table sees.
    SEAT = "seat"
    #: All four hands: nothing a human at the table could see.
    ALL = "all"


class PlayError(ValueError):
    """An illegal action: a card not held, a revoke, play after the last trick."""


@dataclass(frozen=True, slots=True)
class Contract:
    level: int
    denom: Strain
    declarer: Seat
    #: 0 undoubled, 1 doubled, 2 redoubled.
    doubled: int = 0

    def __post_init__(self) -> None:
        if not 1 <= self.level <= 7 or self.denom not in Strain or self.declarer not in Seat:
            raise ValueError(f"not a contract: {self.level}{self.denom} by {self.declarer}")
        if self.doubled not in (0, 1, 2):
            raise ValueError("doubled is 0, 1 or 2")

    @classmethod
    def parse(cls, text: str, declarer: str) -> Contract:
        """`3N`, `4S`, `4SX`, `6HXX`; `NT` is accepted for `N`."""
        body = text.upper().replace("NT", "N")
        doubled = len(body) - len(body.rstrip("X"))
        body = body.rstrip("X")
        if len(body) != 2 or not body[0].isdigit():
            raise ValueError(f"not a contract: {text!r}")
        if body[1] not in Strain or declarer.upper() not in Seat:
            raise ValueError(f"not a contract: {text} by {declarer}")
        return cls(int(body[0]), Strain(body[1]), Seat(declarer.upper()), doubled)

    @property
    def trump(self) -> Suit | None:
        return self.denom.suit

    @property
    def dummy(self) -> Seat:
        return self.declarer.partner

    @property
    def leader(self) -> Seat:
        """Who makes the opening lead: declarer's left-hand opponent."""
        return self.declarer.after()

    @property
    def tricks_needed(self) -> int:
        return self.level + 6

    def __str__(self) -> str:
        return f"{self.level}{self.denom}{'X' * self.doubled} by {self.declarer}"

    def to_json(self) -> dict[str, Any]:
        return {
            "level": self.level,
            "denom": self.denom,
            "declarer": self.declarer,
            "doubled": self.doubled,
        }

    @classmethod
    def from_json(cls, d: dict[str, Any]) -> Contract:
        return cls(d["level"], Strain(d["denom"]), Seat(d["declarer"]), d.get("doubled", 0))


def beats(card: Card, best: Card, trump: Suit | None) -> bool:
    """Does `card` beat `best`, the card currently winning a trick?"""
    if card.suit == best.suit:
        return card.rank.order > best.rank.order
    return card.suit == trump


@dataclass(frozen=True, slots=True)
class Trick:
    leader: Seat
    cards: tuple[Card, ...] = ()

    def seat_of(self, i: int) -> Seat:
        """The seat that played the `i`th card of this trick."""
        return self.leader.after(i)

    @property
    def led(self) -> Suit | None:
        """The suit led, or None before the first card."""
        return self.cards[0].suit if self.cards else None

    @property
    def complete(self) -> bool:
        return len(self.cards) == len(Seat)

    @property
    def next_to_play(self) -> Seat:
        return self.leader.after(len(self.cards))

    def winner(self, trump: Suit | None) -> tuple[Seat, Card] | None:
        """(seat, card) currently winning, or None before the first card."""
        if not self.cards:
            return None
        best = 0
        for i in range(1, len(self.cards)):
            if beats(self.cards[i], self.cards[best], trump):
                best = i
        return self.seat_of(best), self.cards[best]

    def to_json(self) -> dict[str, Any]:
        return {"leader": self.leader, "cards": list(self.cards)}

    @classmethod
    def from_json(cls, d: dict[str, Any]) -> Trick:
        return cls(Seat(d["leader"]), tuple(Card(c) for c in d["cards"]))


def legal_from(holding: Iterable[Card], led: Suit | None) -> list[Card]:
    """The cards a player holding `holding` may play to a trick led in `led`."""
    cards = ordered(holding)
    if led is not None:
        following = [c for c in cards if c.suit == led]
        if following:
            return following
    return cards


@dataclass(frozen=True, slots=True)
class View:
    """What one player knows at their turn. Everything a strategy may read.

    `hands` holds the remaining cards of exactly the seats this view may see.
    `to_play` is the seat whose card is next; `player` is who chooses it, which
    is declarer when it is dummy's turn.
    """

    contract: Contract
    to_play: Seat
    player: Seat
    visibility: Visibility
    hands: Deal
    tricks: tuple[Trick, ...]
    current: Trick
    declarer_tricks: int
    defender_tricks: int

    @property
    def trump(self) -> Suit | None:
        return self.contract.trump

    @property
    def hand(self) -> tuple[Card, ...]:
        """The cards of the seat to play."""
        return self.hands[self.to_play]

    def legal(self) -> list[Card]:
        return legal_from(self.hand, self.current.led)

    def played(self) -> list[tuple[Seat, Card]]:
        """Every (seat, card) played so far, in order, the current trick last."""
        out: list[tuple[Seat, Card]] = []
        for t in (*self.tricks, self.current):
            out.extend((t.seat_of(i), c) for i, c in enumerate(t.cards))
        return out

    def to_json(self) -> dict[str, Any]:
        return {
            "contract": self.contract.to_json(),
            "toPlay": self.to_play,
            "player": self.player,
            "visibility": str(self.visibility),
            "hands": {s: list(h) for s, h in self.hands.items()},
            "tricks": [t.to_json() for t in self.tricks],
            "current": self.current.to_json(),
            "declarerTricks": self.declarer_tricks,
            "defenderTricks": self.defender_tricks,
        }

    @classmethod
    def from_json(cls, d: dict[str, Any]) -> View:
        return cls(
            contract=Contract.from_json(d["contract"]),
            to_play=Seat(d["toPlay"]),
            player=Seat(d["player"]),
            visibility=Visibility(d["visibility"]),
            hands={Seat(s): tuple(Card(c) for c in h) for s, h in d["hands"].items()},
            tricks=tuple(Trick.from_json(t) for t in d["tricks"]),
            current=Trick.from_json(d["current"]),
            declarer_tricks=d["declarerTricks"],
            defender_tricks=d["defenderTricks"],
        )


@dataclass(slots=True)
class Table:
    """One deal being played: the true hands and the cards played so far."""

    deal: Deal
    contract: Contract
    remaining: dict[Seat, set[Card]] = field(init=False)
    tricks: list[Trick] = field(init=False)
    #: The seat that won each trick in `tricks`.
    winners: list[Seat] = field(init=False)
    #: How many of `tricks` declarer's side won.
    declarer_won: int = field(init=False)
    current: Trick = field(init=False)
    plays: list[Card] = field(init=False)

    def __post_init__(self) -> None:
        if set(self.deal) != set(Seat) or any(len(h) != HAND_SIZE for h in self.deal.values()):
            raise ValueError("a deal is 13 cards for each of N, E, S, W")
        if len({c for h in self.deal.values() for c in h}) != 52:
            raise ValueError("a deal holds each of the 52 cards once")
        self.remaining = {s: set(h) for s, h in self.deal.items()}
        self.tricks = []
        self.winners = []
        self.declarer_won = 0
        self.current = Trick(self.contract.leader)
        self.plays = []

    # --- state -------------------------------------------------------------

    @property
    def done(self) -> bool:
        return len(self.tricks) == 13

    @property
    def to_play(self) -> Seat:
        return self.current.next_to_play

    @property
    def player(self) -> Seat:
        """Who chooses the next card: declarer plays dummy's cards."""
        seat = self.to_play
        return self.contract.declarer if seat == self.contract.dummy else seat

    @property
    def dummy_exposed(self) -> bool:
        return bool(self.plays)

    def legal(self) -> list[Card]:
        return legal_from(self.remaining[self.to_play], self.current.led)

    def won_by(self, which: str) -> int:
        """Tricks won so far by `declarer`'s side or the `defenders`."""
        return self.declarer_won if which == "declarer" else len(self.tricks) - self.declarer_won

    # --- actions -----------------------------------------------------------

    def undo(self) -> None:
        """Take back the last card played."""
        if not self.plays:
            raise PlayError("no card has been played")
        if not self.current.cards:
            self.current = self.tricks.pop()
            self.declarer_won -= self.winners.pop().side == self.contract.declarer.side
        card = self.plays.pop()
        self.remaining[self.current.seat_of(len(self.current.cards) - 1)].add(card)
        self.current = Trick(self.current.leader, self.current.cards[:-1])

    def apply(self, card: Card) -> None:
        if self.done:
            raise PlayError("all 13 tricks have been played")
        if card not in self.remaining[self.to_play]:
            raise PlayError(f"{self.to_play} does not hold {card}")
        if card not in self.legal():
            raise PlayError(f"{self.to_play} must follow to {self.current.led}")
        self.remaining[self.to_play].discard(card)
        self.plays.append(card)
        self.current = Trick(self.current.leader, (*self.current.cards, card))
        if self.current.complete:
            won = self.current.winner(self.contract.trump)
            assert won is not None  # a complete trick has cards
            winner = won[0]
            self.tricks.append(self.current)
            self.winners.append(winner)
            self.declarer_won += winner.side == self.contract.declarer.side
            self.current = Trick(winner)

    # --- views -------------------------------------------------------------

    def view(self, player: Seat, visibility: Visibility = Visibility.SEAT) -> View:
        """The view of `player`, who must be the one to choose the next card."""
        if self.done:
            raise PlayError("all 13 tricks have been played")
        if player != self.player:
            raise PlayError(f"it is {self.player}'s turn, not {player}'s")
        return self.seen_by(player, self.to_play, visibility)

    def seen_by(self, player: Seat, to_play: Seat, visibility: Visibility) -> View:
        """What `player` sees now, as if `to_play` were the seat to play.

        For judging a position that look-ahead reaches, whoever's turn it is.
        """
        if visibility is Visibility.ALL:
            seen: Iterable[Seat] = Seat
        else:
            seen = {player, to_play}
            if self.dummy_exposed:
                seen.add(self.contract.dummy)
        return View(
            contract=self.contract,
            to_play=to_play,
            player=player,
            visibility=visibility,
            hands={s: tuple(ordered(self.remaining[s])) for s in Seat if s in seen},
            tricks=tuple(self.tricks),
            current=self.current,
            declarer_tricks=self.won_by("declarer"),
            defender_tricks=self.won_by("defenders"),
        )

    # --- the log -----------------------------------------------------------

    def to_log(self) -> dict[str, Any]:
        return {
            "deal": {s: list(self.deal[s]) for s in Seat},
            "contract": self.contract.to_json(),
            "plays": list(self.plays),
        }

    @classmethod
    def at(cls, view: View, hands: Deal | None = None) -> Table:
        """A table in the position `view` shows, holding `hands` (by default the
        view's own, which must be all four) as the seats' remaining cards."""
        hands = hands if hands is not None else view.hands
        if set(hands) != set(Seat):
            raise ValueError("rebuilding a table needs all four hands")
        deal = {s: list(hands[s]) for s in Seat}
        for seat, card in view.played():
            deal[seat].append(card)
        table = cls({s: tuple(ordered(h)) for s, h in deal.items()}, view.contract)
        for _, card in view.played():
            table.apply(card)
        return table

    @classmethod
    def from_log(cls, log: dict[str, Any]) -> Table:
        deal = {Seat(s): tuple(Card(c) for c in h) for s, h in log["deal"].items()}
        table = cls(deal, Contract.from_json(log["contract"]))
        for card in log["plays"]:
            table.apply(Card(card))
        return table
