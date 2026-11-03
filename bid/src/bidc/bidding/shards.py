"""Bidding a dealt hand from the sharded format (`bidc.export.shards`).

The same questions `Bidder` answers from `bids.db`, answered from the files a
browser fetches: `index.json`, `meanings.json` and `nodes/<k>.json`. It is for
places SQLite cannot go, such as a Python Worker, so it imports nothing beyond
the standard library and the rest of `bidc`'s pure modules.

Every file arrives through `load`, awaited: a `fetch` in a Worker, a file read
in tests. Only the shards an auction walks through are loaded, once each.
"""

from __future__ import annotations

import json
from collections.abc import Awaitable, Callable, Iterable, Sequence
from pathlib import Path
from typing import Any

from bidc.core.calls import Call

from .choose import Choice, Hand, Option, open_position, pick

Load = Callable[[str], Awaitable[Any]]


def files(export_dir: Path | str) -> Load:
    """A `load` that reads a sharded export from disk."""
    root = Path(export_dir)

    async def load(name: str) -> Any:
        return json.loads((root / name).read_text(encoding="utf-8"))

    return load


def _segment(call: dict[str, Any]) -> str:
    if call["kind"] == "bid":
        return Call.bid(call["level"], call["strain"]).segment
    return {"pass": "P", "double": "X", "redouble": "XX"}[call["kind"]]


def _option(meaning: dict[str, Any]) -> Option:
    return Option(
        call=_segment(meaning["call"]),
        priority=meaning.get("priority") or 0,
        when=meaning["when"],
        why=meaning.get("why") or "",
        promises=tuple(meaning["promises"]),
        convention=meaning.get("conventionId"),
    )


class ShardBidder:
    """One system's sharded export. Open it with `await ShardBidder.open(id, load)`."""

    def __init__(self, system_id: str, load: Load, index: dict, meanings: list[dict]) -> None:
        self.id = system_id
        self.version: str = index["version"]
        self._load = load
        self._roots: list[int] = index["roots"]
        self._shard_size: int = index["shardSize"]
        self._meanings = [_option(m) for m in meanings]
        self._shards: dict[int, list[list[int]]] = {}
        self._options: dict[str, tuple[Option, ...] | None] = {}

    @classmethod
    async def open(cls, system_id: str, load: Load) -> ShardBidder:
        index = await load("index.json")
        meanings = await load("meanings.json")
        return cls(system_id, load, index, meanings)

    async def _entry(self, node: int) -> list[int]:
        k, i = divmod(node, self._shard_size)
        if k not in self._shards:
            self._shards[k] = await self._load(f"nodes/{k}.json")
        return self._shards[k][i]

    async def _children(self, path: str) -> list[int] | None:
        """The nodes below `path`; None when the system does not reach it."""
        kids = self._roots
        for segment in path.split("/") if path else ():
            for node in kids:
                meaning, *below = await self._entry(node)
                if self._meanings[meaning].call == segment:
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

    async def choose(self, cards: Iterable[str] | Hand, auction: Sequence[str]) -> Choice:
        """The call the system makes holding `cards` after `auction`."""
        hand = cards if isinstance(cards, Hand) else Hand.of(cards)
        path = open_position(auction)
        return pick(self.id, await self.options(path), hand, auction)
