"""Who sits at the table, and where their systems and strategies come from."""

from __future__ import annotations

import json
from dataclasses import dataclass
from pathlib import Path

from bidc.bidder import Bidder
from playc.runtime import Bot

ROOT = Path(__file__).resolve().parents[2]
#: `systems/<id>/` as `bidc export --all` writes them, and `strategies/<id>/`
#: as `playc build` writes them.
DEFAULT_OUT = ROOT / "out"


@dataclass(frozen=True, slots=True)
class Team:
    """A partnership: the system both partners bid and the strategy both play."""

    system: str
    strategy: str

    def __str__(self) -> str:
        return f"{self.system}/{self.strategy}"


@dataclass(frozen=True, slots=True)
class Lineup:
    """The two teams at one table."""

    ns: Team
    ew: Team

    def team(self, seat: str) -> Team:
        return self.ns if seat in "NS" else self.ew

    def swapped(self) -> Lineup:
        """The same teams, sitting the other way round."""
        return Lineup(self.ew, self.ns)

    def to_json(self) -> dict[str, dict[str, str]]:
        return {
            side: {"system": t.system, "strategy": t.strategy}
            for side, t in (("ns", self.ns), ("ew", self.ew))
        }


class Library:
    """Bidders and bots, each loaded once and shared by every hand.

    `root` holds `systems/` and `strategies/`; `just sim prepare` fills the
    default one.
    """

    def __init__(self, root: Path | str = DEFAULT_OUT) -> None:
        self.root = Path(root)
        self._bidders: dict[str, Bidder] = {}
        self._bots: dict[str, Bot] = {}

    def bidder(self, system: str) -> Bidder:
        if system not in self._bidders:
            self._bidders[system] = Bidder(self.root / "systems" / system)
        return self._bidders[system]

    def bot(self, strategy: str) -> Bot:
        if strategy not in self._bots:
            path = self.root / "strategies" / strategy / "strategy.json"
            if not path.is_file():
                raise FileNotFoundError(f"no {path}; run `just sim prepare`")
            self._bots[strategy] = Bot(json.loads(path.read_text()))
        return self._bots[strategy]

    def close(self) -> None:
        for b in self._bidders.values():
            b.close()
        self._bidders.clear()


_default: Library | None = None


def default_library() -> Library:
    """The library in `DEFAULT_OUT`, opened on first use."""
    global _default
    if _default is None:
        _default = Library()
    return _default
