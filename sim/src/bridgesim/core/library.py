"""Who sits at the table, and where their systems and strategies come from."""

from __future__ import annotations

import json
from dataclasses import dataclass
from pathlib import Path
from typing import NotRequired, TypedDict

from bidreader.bidder import System, SystemEntry, load_emitted
from bridgetypes.seats import Seat, Side
from playc.runtime.bot import Bot

ROOT = Path(__file__).resolve().parents[3]
#: `systems/`, the modules `bidc emit --python-out` writes, and
#: `strategies/<id>/` as `playc build` writes them.
DEFAULT_OUT = ROOT / "out"


class TeamJson(TypedDict):
    system: str
    strategy: str | None
    doubleDummy: NotRequired[bool]


class LineupJson(TypedDict):
    ns: TeamJson
    ew: TeamJson


@dataclass(frozen=True, slots=True)
class Team:
    """A partnership: the system both partners bid, and how both play. A team
    plays by a `strategy`, or `double_dummy`, seeing every card and playing
    perfectly; a team that only bids needs neither."""

    system: str
    strategy: str | None = None
    double_dummy: bool = False

    def __post_init__(self) -> None:
        if self.strategy and self.double_dummy:
            raise ValueError("a team plays by a strategy or double dummy, not both")

    def __str__(self) -> str:
        if self.double_dummy:
            return f"{self.system} (double dummy)"
        return f"{self.system}/{self.strategy}" if self.strategy else self.system

    def to_json(self) -> TeamJson:
        out = TeamJson(system=self.system, strategy=self.strategy)
        if self.double_dummy:
            out["doubleDummy"] = True
        return out


@dataclass(frozen=True, slots=True)
class Lineup:
    """The two teams at one table."""

    ns: Team
    ew: Team

    def team(self, seat: Seat) -> Team:
        return self.ns if seat.side is Side.NS else self.ew

    def swapped(self) -> Lineup:
        """The same teams, sitting the other way round."""
        return Lineup(self.ew, self.ns)

    def to_json(self) -> LineupJson:
        return LineupJson(ns=self.ns.to_json(), ew=self.ew.to_json())


class Library:
    """Bidders and bots, each loaded once and shared by every hand.

    `root` holds `systems/` and `strategies/`; `just sim prepare` fills the
    default one.
    """

    def __init__(self, root: Path | str = DEFAULT_OUT) -> None:
        self.root = Path(root)
        self._systems: dict[str, SystemEntry] | None = None
        self._bidders: dict[str, System] = {}
        self._bots: dict[str, Bot] = {}

    def bidder(self, system: str) -> System:
        if system not in self._bidders:
            if self._systems is None:
                self._systems = load_emitted(self.root / "systems")
            if system not in self._systems:
                known = ", ".join(self._systems)
                raise KeyError(f"no system {system!r} in {self.root / 'systems'}; it has {known}")
            self._bidders[system] = self._systems[system].load()
        return self._bidders[system]

    def bot(self, strategy: str) -> Bot:
        if strategy not in self._bots:
            path = self.root / "strategies" / strategy / "strategy.json"
            if not path.is_file():
                raise FileNotFoundError(f"no {path}; run `just sim prepare`")
            self._bots[strategy] = Bot(json.loads(path.read_text()))
        return self._bots[strategy]


_default: Library | None = None


def default_library() -> Library:
    """The library in `DEFAULT_OUT`, opened on first use."""
    global _default
    if _default is None:
        _default = Library()
    return _default
