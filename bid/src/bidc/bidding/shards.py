"""Bidding a dealt hand from the sharded format (`bidc.export.shards`).

The same questions `Bidder` answers from `bids.db`, answered from the files a
browser fetches: `index.json`, `meanings.json` and `nodes/<k>.json`. It is for
places SQLite cannot go, such as a Python Worker, so it imports nothing beyond
the standard library and the rest of `bidc`'s pure modules.

Every file arrives through `load`, awaited: a `fetch` in a Worker, a file read
in tests, as the JSON value it holds. Only the shards an auction walks through
are loaded, once each, and each is checked against its format as it arrives:
a file of the wrong shape is a `ValueError` naming it.
"""

from __future__ import annotations

import json
from collections.abc import Awaitable, Callable, Iterable, Sequence
from pathlib import Path
from typing import cast

from bidc.core.hands.constraints.constraint import Constraint
from bridgetypes.artifacts import Meaning, ShardIndex, ShardTotals
from bridgetypes.calls import Call, call_from_json
from bridgetypes.cards import Card

from .choose import Choice, Hand, Option, open_position, pick

Load = Callable[[str], Awaitable[object]]
#: One shard: for each of its nodes, its meaning's index, then its children's.
Shard = list[list[int]]


def files(export_dir: Path | str) -> Load:
    """A `load` that reads a sharded export from disk."""
    root = Path(export_dir)

    async def load(name: str) -> object:
        return json.loads((root / name).read_text(encoding="utf-8"))

    return load


def _ints(value: object) -> bool:
    return isinstance(value, list) and all(
        isinstance(i, int) and not isinstance(i, bool) for i in cast(list[object], value)
    )


def _has(d: dict[str, object], key: str, kind: type[int] | type[str]) -> bool:
    """Is `d[key]` a `kind`? JSON's `true` is not an int here."""
    value = d.get(key)
    return isinstance(value, kind) and not isinstance(value, bool)


def check_index(value: object) -> ShardIndex:
    """`index.json`, checked to be a `ShardIndex`."""
    if not isinstance(value, dict):
        raise ValueError("index.json is not an object")
    d = cast(dict[str, object], value)
    stats = d.get("stats")
    if not (
        all(_has(d, k, str) for k in ("version", "source"))
        and all(_has(d, k, int) for k in ("nodes", "shardSize"))
        and _ints(d.get("roots"))
        and isinstance(stats, dict)
        and all(_has(cast(dict[str, object], stats), k, int) for k in ShardTotals.__required_keys__)
    ):
        raise ValueError(f"index.json is not a shard index: {sorted(d)}")
    if cast(int, d["shardSize"]) <= 0:
        raise ValueError("index.json: shardSize must be positive")
    return cast(ShardIndex, d)


def check_meanings(value: object) -> list[Meaning]:
    """`meanings.json`, checked to be a list of `Meaning`s."""
    if not isinstance(value, list):
        raise ValueError("meanings.json is not a list")
    out: list[Meaning] = []
    for i, m in enumerate(cast(list[object], value)):
        if not isinstance(m, dict):
            raise ValueError(f"meanings.json[{i}] is not an object")
        d = cast(dict[str, object], m)
        promises = d.get("promises")
        ok = (
            isinstance(d.get("call"), dict)
            and isinstance(d.get("when"), dict)
            and _has(d, "display", str)
            and isinstance(promises, list)
            and all(isinstance(p, str) for p in cast(list[object], promises))
            and all(k not in d or _has(d, k, str) for k in ("why", "conventionId"))
            and ("priority" not in d or _has(d, "priority", int))
        )
        if not ok:
            raise ValueError(f"meanings.json[{i}] is not a meaning: {d!r}")
        out.append(cast(Meaning, d))
    return out


def check_shard(name: str, value: object) -> Shard:
    """`nodes/<k>.json`, checked to be lists of indices."""
    if not isinstance(value, list) or not all(_ints(n) and n for n in cast(list[object], value)):
        raise ValueError(f"{name} is not a list of nodes")
    return cast(Shard, value)


def _option(meaning: Meaning) -> Option:
    return Option(
        call=call_from_json(meaning["call"]),
        priority=meaning.get("priority") or 0,
        when=Constraint.from_json(meaning["when"]),
        why=meaning.get("why") or "",
        promises=tuple(meaning["promises"]),
        convention=meaning.get("conventionId"),
    )


class ShardBidder:
    """One system's sharded export. Open it with `await ShardBidder.open(id, load)`."""

    def __init__(
        self, system_id: str, load: Load, index: ShardIndex, meanings: list[Meaning]
    ) -> None:
        self.id = system_id
        self.version = index["version"]
        self._load = load
        self._roots = index["roots"]
        self._shard_size = index["shardSize"]
        self._meanings = [_option(m) for m in meanings]
        self._shards: dict[int, Shard] = {}
        self._options: dict[str, tuple[Option, ...] | None] = {}

    @classmethod
    async def open(cls, system_id: str, load: Load) -> ShardBidder:
        index = check_index(await load("index.json"))
        meanings = check_meanings(await load("meanings.json"))
        return cls(system_id, load, index, meanings)

    async def _entry(self, node: int) -> list[int]:
        k, i = divmod(node, self._shard_size)
        if k not in self._shards:
            name = f"nodes/{k}.json"
            self._shards[k] = check_shard(name, await self._load(name))
        return self._shards[k][i]

    async def _children(self, path: str) -> list[int] | None:
        """The nodes below `path`; None when the system does not reach it."""
        kids = self._roots
        for segment in path.split("/") if path else ():
            for node in kids:
                meaning, *below = await self._entry(node)
                if self._meanings[meaning].call.segment == segment:
                    kids = below
                    break
            else:
                return None
        return kids

    async def options(self, path: str) -> tuple[Option, ...] | None:
        """The calls the system makes at `path`, highest priority first; None
        when the system does not reach the position at all."""
        if path not in self._options:
            kids = await self._children(path)
            if kids is None:
                self._options[path] = None
            else:
                opts = [self._meanings[(await self._entry(n))[0]] for n in kids]
                # Stable: at equal priority, the export's order.
                self._options[path] = tuple(sorted(opts, key=lambda o: -o.priority))
        return self._options[path]

    async def choose(self, cards: Iterable[Card] | Hand, auction: Sequence[Call]) -> Choice:
        """The call the system makes holding `cards` after `auction`."""
        hand = cards if isinstance(cards, Hand) else Hand.of(cards)
        path = open_position(auction)
        return pick(self.id, await self.options(path), hand, auction)
