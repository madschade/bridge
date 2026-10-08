"""Bidding a dealt hand from an exported system.

`bidc export` writes a system as rows keyed by auction: at each position, the
calls the system makes there, each with the `when` a hand must satisfy and the
`priority` that settles overlaps. A `Bidder` reads one export and answers one
question: holding these thirteen cards, after these calls, what does the system
call?

It is the consumer the export is written for, so it resolves exactly as one
should: the highest-priority call whose `when` the hand satisfies. Disjointness
at equal priority, proved by the compiler, makes that call unique.

The export holds only auctions the system itself produces. An auction it does
not hold, such as one where the opponents play a different system and made a
call this one never makes, has no rule; the bidder passes there and says so in
the `Choice`, so a caller can count how often it happens.

A card is two characters, suit then rank: `SA`, `HT`, `C2`. A call is its path
segment: `1C`, `3N`, `P`, `X`, `XX`.
"""

from __future__ import annotations

import json
import sqlite3
from collections.abc import Iterable, Sequence
from dataclasses import dataclass
from functools import cached_property
from pathlib import Path
from typing import Any

from .calls import parse_call, parse_path
from .hands import SUITS, HandClass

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


class Bidder:
    """One exported system, read from its directory (the one holding `bids.db`).

    The export is queried a position at a time and nothing else is loaded, so
    a bidder is cheap to open, and each process opens its own.
    """

    def __init__(self, export_dir: Path | str) -> None:
        self.dir = Path(export_dir)
        db = self.dir / "bids.db"
        if not db.is_file():
            raise FileNotFoundError(f"no bids.db in {self.dir}; run `bidc export`")
        self.id = self.dir.name
        self._db = sqlite3.connect(f"file:{db}?mode=ro", uri=True)
        self._options: dict[str, tuple[Option, ...] | None] = {}

    def close(self) -> None:
        self._db.close()

    def __enter__(self) -> Bidder:
        return self

    def __exit__(self, *_: object) -> None:
        self.close()

    @cached_property
    def name(self) -> str:
        index = self.dir.parent / "systems.json"
        if index.is_file():
            for s in json.loads(index.read_text()):
                if s["id"] == self.id:
                    return s["name"]
        return self.id

    def options(self, path: str) -> tuple[Option, ...] | None:
        """The calls the system makes at `path`, highest priority first; None
        when the system does not reach the position at all."""
        if path not in self._options:
            self._options[path] = self._read(path)
        return self._options[path]

    def _read(self, path: str) -> tuple[Option, ...] | None:
        if path:
            row = self._db.execute("SELECT 1 FROM bids WHERE path = ?", (path,)).fetchone()
            if row is None:
                return None
        rows = self._db.execute(
            "SELECT path, priority, when_json, why, promises_json, convention_id"
            " FROM bids WHERE parent_path = ? ORDER BY ordinal",
            (path,),
        ).fetchall()
        opts = [
            Option(
                call=p.rsplit("/", 1)[-1],
                priority=prio or 0,
                when=json.loads(when),
                why=why or "",
                promises=tuple(json.loads(promises)),
                convention=conv,
            )
            for p, prio, when, why, promises, conv in rows
        ]
        # Stable: at equal priority, the export's order.
        return tuple(sorted(opts, key=lambda o: -o.priority))

    def choose(self, cards: Iterable[str] | Hand, auction: Sequence[str]) -> Choice:
        """The call the system makes holding `cards` after `auction`."""
        hand = cards if isinstance(cards, Hand) else Hand.of(cards)
        state = parse_path("/".join(auction))
        if state.finished:
            raise ValueError(f"the auction {'-'.join(auction)} is over")
        path = position(auction)
        hc = hand.klass
        for opt in self.options(path) or ():
            if holds(opt.when, hand, hc):
                if not state.is_legal(parse_call(opt.call)):
                    raise ValueError(f"{self.id}: {opt.call} is not legal after {path!r}")
                return Choice(opt.call, path, True, opt.why, opt.promises, opt.convention)
        return Choice("P", path, False)
