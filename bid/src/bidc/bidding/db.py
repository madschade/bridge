"""Bidding a dealt hand from an exported system's `bids.db`.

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
"""

from __future__ import annotations

import json
import sqlite3
from collections.abc import Iterable, Sequence
from functools import cached_property
from pathlib import Path

from bidc.core.hands.constraints.constraint import Constraint
from bridgetypes.artifacts import SystemHeader
from bridgetypes.calls import Call, parse_call
from bridgetypes.cards import Card

from .choose import Choice, Hand, Option, open_position, pick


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
            headers: list[SystemHeader] = json.loads(index.read_text())
            for s in headers:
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
                call=parse_call(p.rsplit("/", 1)[-1]),
                priority=prio or 0,
                when=Constraint.from_json(json.loads(when)),
                why=why or "",
                promises=tuple(json.loads(promises)),
                convention=conv,
            )
            for p, prio, when, why, promises, conv in rows
        ]
        # Stable: at equal priority, the export's order.
        return tuple(sorted(opts, key=lambda o: -o.priority))

    def choose(self, cards: Iterable[Card] | Hand, auction: Sequence[Call]) -> Choice:
        """The call the system makes holding `cards` after `auction`."""
        hand = cards if isinstance(cards, Hand) else Hand.of(cards)
        path = open_position(auction)
        return pick(self.id, self.options(path), hand, auction)
