"""Choosing a call: a hand, the options at a position, and the one that fits.

Every bidder decides through `pick`, whatever it reads its options from, so two
bidders over the same system cannot disagree. Pure Python: no SQLite, no I/O.

A card is two characters, suit then rank: `SA`, `HT`, `C2`. A call is its path
segment: `1C`, `3N`, `P`, `X`, `XX`.
"""

from __future__ import annotations

from collections.abc import Iterable, Sequence
from dataclasses import dataclass
from typing import Any

from bidc.core.hands import SUITS, HandClass
from bridgetypes.auction import parse_path
from bridgetypes.calls import parse_call

RANKS = "23456789TJQKA"
_HCP = {"A": 4, "K": 3, "Q": 2, "J": 1}


@dataclass(frozen=True, slots=True)
class Hand:
    """Thirteen cards, and every fact a `when` reads from them."""

    cards: tuple[str, ...]

    @classmethod
    def of(cls, cards: Iterable[str]) -> Hand:
        cards = tuple(cards)
        if len(cards) != 13 or len(set(cards)) != 13:
            raise ValueError(f"a hand is 13 distinct cards, given {cards!r}")
        for c in cards:
            if len(c) != 2 or c[0] not in SUITS or c[1] not in RANKS:
                raise ValueError(f"not a card: {c!r}")
        return cls(cards)

    def holding(self, suit: str) -> str:
        """The ranks held in `suit`."""
        return "".join(c[1] for c in self.cards if c[0] == suit)

    @property
    def shape(self) -> tuple[int, int, int, int]:
        """Lengths in the order of `SUITS`: clubs first."""
        return tuple(len(self.holding(s)) for s in SUITS)  # type: ignore[return-value]

    @property
    def klass(self) -> HandClass:
        """The hand's class: the valuations the compiler proves the system over."""
        ranks = [c[1] for c in self.cards]
        return HandClass(
            self.shape,
            sum(_HCP.get(r, 0) for r in ranks),
            ranks.count("A"),
            ranks.count("K"),
        )

    def top(self, suit: str) -> int:
        """How many of the suit's ace, king and queen the hand holds."""
        return sum(r in "AKQ" for r in self.holding(suit))

    def ak(self, suit: str) -> int:
        """How many of the suit's ace and king the hand holds."""
        return sum(r in "AK" for r in self.holding(suit))

    def side_ak(self, trump: str) -> int:
        """Aces and kings outside `trump`."""
        return sum(self.ak(s) for s in SUITS if s != trump)


def _within(rng: dict[str, Any], value: int) -> bool:
    lo, hi = rng.get("min"), rng.get("max")
    return (lo is None or value >= lo) and (hi is None or value <= hi)


def holds(when: dict[str, Any], hand: Hand, klass: HandClass | None = None) -> bool:
    """Does `hand` satisfy an exported `when`?

    Top-level keys are ANDed, with the `anyOf` and with each group in `allOf`;
    `notes` are text and never evaluated; `{}` matches every hand.
    """
    hc = klass or hand.klass
    for key, v in when.items():
        match key:
            case "hcp":
                ok = _within(v, hc.hcp)
            case "totalPoints":
                ok = _within(v, hc.total_points())
            case "supportPoints":
                ok = _within(v, hc.support_points(v["trump"]))
            case "ruleOf20":
                ok = _within(v, hc.rule_of_20())
            case "length":
                ok = all(_within(r, hc.length(s)) for s, r in v.items())
            case "shortness":
                ok = _within(v, hc.shortest)
            case "doubletons":
                ok = _within(v, hc.doubletons)
            case "aces":
                ok = _within(v, hc.aces)
            case "kings":
                ok = _within(v, hc.kings)
            case "top":
                ok = all(_within(r, hand.top(s)) for s, r in v.items())
            case "ak":
                ok = all(_within(r, hand.ak(s)) for s, r in v.items())
            case "sideAk":
                ok = _within(v, hand.side_ak(v["trump"]))
            case "longer":
                ok = all(
                    hc.length(lg["longer"]) >= hc.length(lg["shorter"])
                    if lg.get("orEqual")
                    else hc.length(lg["longer"]) > hc.length(lg["shorter"])
                    for lg in v
                )
            case "anyOf":
                ok = any(holds(w, hand, hc) for w in v)
            case "allOf":
                ok = all(holds(w, hand, hc) for w in v)
            case "notes":
                ok = True
            case _:
                raise ValueError(f"unknown `when` key {key!r}")
        if not ok:
            return False
    return True


def position(auction: Sequence[str]) -> str:
    """The exported path that describes the position after `auction`.

    Opening does not depend on how many players passed first, so the export
    starts every auction at its first bid: leading passes are dropped.
    """
    calls = list(auction)
    while calls and calls[0] == "P":
        calls.pop(0)
    return "/".join(calls)


@dataclass(frozen=True, slots=True)
class Option:
    """One call the system makes at a position."""

    call: str
    priority: int
    when: dict[str, Any]
    why: str
    promises: tuple[str, ...]
    convention: str | None


@dataclass(frozen=True, slots=True)
class Choice:
    """The call made, and what the system said about it."""

    call: str
    #: The exported path the call was looked up at.
    path: str
    #: False when the system has no rule for this position and hand, and the
    #: bidder passed for want of one.
    found: bool
    why: str = ""
    promises: tuple[str, ...] = ()
    convention: str | None = None

    def to_json(self) -> dict[str, Any]:
        out: dict[str, Any] = {"call": self.call, "path": self.path, "found": self.found}
        if self.why:
            out["why"] = self.why
        if self.promises:
            out["promises"] = list(self.promises)
        if self.convention:
            out["convention"] = self.convention
        return out


def open_position(auction: Sequence[str]) -> str:
    """`position(auction)`, refusing an auction that is already over."""
    if parse_path("/".join(auction)).finished:
        raise ValueError(f"the auction {'-'.join(auction)} is over")
    return position(auction)


def pick(
    system_id: str, options: Sequence[Option] | None, hand: Hand, auction: Sequence[str]
) -> Choice:
    """The first of `options` (highest priority first) that `hand` holds; a
    pass, not found, when none does. Every bidder decides through this."""
    state = parse_path("/".join(auction))
    path = position(auction)
    hc = hand.klass
    for opt in options or ():
        if holds(opt.when, hand, hc):
            if not state.is_legal(parse_call(opt.call)):
                raise ValueError(f"{system_id}: {opt.call} is not legal after {path!r}")
            return Choice(opt.call, path, True, opt.why, opt.promises, opt.convention)
    return Choice("P", path, False)
