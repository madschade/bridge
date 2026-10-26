"""A corpus of deals with their double-dummy tables, in SQLite.

A deal never changes, and neither do the tricks each strain takes from each
seat with perfect play, so they are worth working out once and keeping. Each
row is one board as the simulator deals it, `board_deal(seed, board)`, so a
corpus lines up with every run made from the same seed.

One table, `deals`:

    seed, board     which board: the simulator's deal for that seed and number
    dealer, vul     the board's dealer (N E S W) and vulnerability (- NS EW all)
    deal            the four hands in PBN, North first
    c_n ... nt_w    tricks for the declarer with perfect play all round, by
                    strain (c d h s nt) and declarer (n e s w): `s_n` is
                    spades by North
"""

from __future__ import annotations

import sqlite3
from collections.abc import Callable, Iterator
from dataclasses import dataclass
from pathlib import Path

import dds3

from playc.cards import SEATS, ordered
from playc.engine import Contract
from score import duplicate

from .dd import pbn
from .hand import Deal, board_deal

#: `data/deals.db` at the root of the repository.
DEFAULT_PATH = Path(__file__).resolve().parents[3] / "data" / "deals.db"

STRAINS = ("c", "d", "h", "s", "nt")
DECLARERS = ("n", "e", "s", "w")
TRICK_COLUMNS = tuple(f"{s}_{d}" for s in STRAINS for d in DECLARERS)

#: DDS lists strains spades, hearts, diamonds, clubs, notrump.
_DDS_STRAIN = {"s": 0, "h": 1, "d": 2, "c": 3, "nt": 4}
#: Deals per call to DDS, which spreads each call over every core.
_BATCH = 32

_SCHEMA = f"""
CREATE TABLE IF NOT EXISTS deals (
  seed    INTEGER NOT NULL,
  board   INTEGER NOT NULL,
  dealer  TEXT NOT NULL,
  vul     TEXT NOT NULL,
  deal    TEXT NOT NULL,
  {", ".join(f"{c} INTEGER NOT NULL" for c in TRICK_COLUMNS)},
  PRIMARY KEY (seed, board)
)
"""


@dataclass(frozen=True, slots=True)
class Board:
    """One row: a board, its deal, and its double-dummy tricks."""

    seed: int
    board: int
    deal: Deal
    #: Tricks by column name: `tricks["s_n"]` is spades by North.
    tricks: dict[str, int]

    def declarer_tricks(self, contract: Contract) -> int:
        """The tricks declarer takes in `contract` with perfect play."""
        strain = "nt" if contract.denom == "N" else contract.denom.lower()
        return self.tricks[f"{strain}_{contract.declarer.lower()}"]


def _tables(deals: list[Deal]) -> list[dict[str, int]]:
    """The double-dummy table of each deal, by column name."""
    out = []
    for i in range(0, len(deals), _BATCH):
        batch = deals[i : i + _BATCH]
        result = dds3.calc_all_tables_pbn([pbn(d) for d in batch], mode=-1)
        for table in result["tables"][: len(batch)]:
            res = table["res_table"]
            out.append(
                {
                    f"{s}_{d}": res[_DDS_STRAIN[s]][j]
                    for s in STRAINS
                    for j, d in enumerate(DECLARERS)
                }
            )
    return out


def build(
    n: int,
    seed: int = 1,
    first: int = 1,
    path: Path | str = DEFAULT_PATH,
    progress: Callable[[int, int], None] | None = None,
) -> int:
    """Add boards `first` to `first + n - 1` of `seed` to the corpus at `path`,
    skipping any it already holds. Returns how many it added.

    Boards are solved and written in chunks, so an interrupted build keeps
    what it finished and the next one carries on. `progress(done, total)` is
    called after each chunk.
    """
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    with sqlite3.connect(path) as db:
        db.execute(_SCHEMA)
        have = {
            b
            for (b,) in db.execute(
                "SELECT board FROM deals WHERE seed = ? AND board BETWEEN ? AND ?",
                (seed, first, first + n - 1),
            )
        }
        todo = [b for b in range(first, first + n) if b not in have]
        insert = (
            f"INSERT INTO deals (seed, board, dealer, vul, deal, {', '.join(TRICK_COLUMNS)})"
            f" VALUES ({', '.join('?' * (5 + len(TRICK_COLUMNS)))})"
        )
        chunk = _BATCH * 8
        for i in range(0, len(todo), chunk):
            boards = todo[i : i + chunk]
            deals = [board_deal(seed, b)[0] for b in boards]
            rows = [
                (
                    seed,
                    b,
                    duplicate.dealer(b),
                    duplicate.vulnerability(b),
                    pbn(d),
                    *(t[c] for c in TRICK_COLUMNS),
                )
                for b, d, t in zip(boards, deals, _tables(deals), strict=True)
            ]
            db.executemany(insert, rows)
            db.commit()
            if progress:
                progress(i + len(boards), len(todo))
    return len(todo)


def _parse(pbn_deal: str) -> Deal:
    """The hands of a PBN deal written North first."""
    hands = pbn_deal.removeprefix("N:").split(" ")
    return {
        seat: tuple(ordered(s + r for s, rs in zip("SHDC", h.split("."), strict=True) for r in rs))
        for seat, h in zip(SEATS, hands, strict=True)
    }


class Corpus:
    """A corpus to read: `Corpus()` opens `data/deals.db`.

    `corpus.db` is the SQLite connection, for queries of your own.
    """

    def __init__(self, path: Path | str = DEFAULT_PATH) -> None:
        path = Path(path)
        if not path.is_file():
            raise FileNotFoundError(f"no corpus at {path}; build one with `just sim corpus`")
        self.db = sqlite3.connect(f"file:{path}?mode=ro", uri=True)

    def __len__(self) -> int:
        return self.db.execute("SELECT count(*) FROM deals").fetchone()[0]

    def __enter__(self) -> Corpus:
        return self

    def __exit__(self, *_: object) -> None:
        self.db.close()

    def board(self, board: int, seed: int = 1) -> Board | None:
        """One board, or None when the corpus does not hold it."""
        row = self.db.execute(
            f"SELECT seed, board, deal, {', '.join(TRICK_COLUMNS)} FROM deals"
            " WHERE seed = ? AND board = ?",
            (seed, board),
        ).fetchone()
        return self._board(row) if row else None

    def boards(self, seed: int = 1) -> Iterator[Board]:
        """Every board of `seed`, in board order."""
        rows = self.db.execute(
            f"SELECT seed, board, deal, {', '.join(TRICK_COLUMNS)} FROM deals"
            " WHERE seed = ? ORDER BY board",
            (seed,),
        )
        for row in rows:
            yield self._board(row)

    @staticmethod
    def _board(row: tuple) -> Board:
        seed, board, deal, *tricks = row
        return Board(seed, board, _parse(deal), dict(zip(TRICK_COLUMNS, tricks, strict=True)))
