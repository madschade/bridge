"""`ShardBidder` answers exactly as `Bidder`, from the sharded files."""

from __future__ import annotations

import asyncio
import subprocess
import sys
from typing import cast

import pytest

from bidc.bidding.db import Bidder
from bidc.bidding.shards import ShardBidder, files
from bidc.export.db import write_db
from bidc.export.rows import FlatRows
from bidc.export.shards import write_shards

from .test_bidder import STRONG, WEAK, calls


@pytest.fixture(scope="module")
def both(tmp_path_factory, compiled):
    root = tmp_path_factory.mktemp("web_bidder")
    (root / "db").mkdir()
    write_db(root / "db" / "bids.db", FlatRows(compiled))
    # A small shard size, so walks cross shard boundaries.
    write_shards(FlatRows(compiled), root / "web", "test", shard_size=7)
    with Bidder(root / "db") as db:
        yield db, asyncio.run(ShardBidder.open("mini", files(root / "web")))


def paths(db: Bidder) -> list[str]:
    rows = db._db.execute("SELECT path FROM bids ORDER BY rowid").fetchall()
    return ["", *(p for (p,) in rows)]


def test_every_position_has_the_same_options(both):
    db, web = both
    every = paths(db)
    assert len(every) > 3 * 7  # several shards

    async def compare() -> list[str]:
        return [p for p in every if await web.options(p) != db.options(p)]

    assert asyncio.run(compare()) == []


def test_a_position_the_system_does_not_reach_is_none_in_both(both):
    db, web = both
    for path in ("7N", "1C/7N", "1C/P/P/P/7N"):
        assert asyncio.run(web.options(path)) is None
        assert db.options(path) is None


def test_the_same_hand_gets_the_same_call(both):
    db, web = both
    for hand in (STRONG, WEAK):
        for path in ("", "P", "P/P/P", "1C", "1C/P"):
            auction = calls(path)
            assert asyncio.run(web.choose(hand, auction)) == db.choose(hand, auction)


def test_a_finished_auction_takes_no_call(both):
    _, web = both
    with pytest.raises(ValueError, match="is over"):
        asyncio.run(web.choose(STRONG, calls("P/P/P/P")))


def test_each_shard_is_loaded_once(tmp_path, compiled):
    write_shards(FlatRows(compiled), tmp_path, "test", shard_size=7)
    read = files(tmp_path)
    loaded: list[str] = []

    async def load(name: str):
        loaded.append(name)
        return await read(name)

    async def walk() -> None:
        web = await ShardBidder.open("mini", load)
        for path in ("", "1C", "1C/P", "", "1C"):
            await web.options(path)

    asyncio.run(walk())
    assert len(loaded) == len(set(loaded))


def test_the_reader_loads_without_sqlite():
    """A Python Worker has no SQLite; the reader must not need it."""
    code = "import sys; sys.modules['sqlite3'] = None; import bidc.bidding.shards"
    subprocess.run([sys.executable, "-c", code], check=True)


@pytest.mark.parametrize(
    ("bad", "message"),
    [
        ("index.json", "index.json is not a shard index"),
        ("meanings.json", r"meanings.json\[0\] is not a meaning"),
        ("nodes/0.json", "nodes/0.json is not a list of nodes"),
    ],
)
def test_a_file_of_the_wrong_shape_is_refused(tmp_path, compiled, bad, message):
    write_shards(FlatRows(compiled), tmp_path, "test", shard_size=7)
    read = files(tmp_path)

    async def load(name: str) -> object:
        value = await read(name)
        if name != bad:
            return value
        if name == "index.json":
            return {**cast(dict[str, object], value), "roots": ["1C"]}
        if name == "meanings.json":
            return [{"call": {"kind": "pass"}}]
        return [["0"]]

    async def walk() -> None:
        web = await ShardBidder.open("mini", load)
        await web.options("1C")

    with pytest.raises(ValueError, match=message):
        asyncio.run(walk())
