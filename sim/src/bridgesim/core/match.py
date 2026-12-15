"""Two teams compared at duplicate.

Each deal is played at two tables: team A sits North-South at the first and
East-West at the second, with team B opposite. Both tables hold the same cards,
so the luck of the deal cancels and the difference between the two scores is
what the teams did with them. That difference, converted to IMPs, is the result
of the board.
"""

from __future__ import annotations

from collections import Counter
from collections.abc import Iterator
from dataclasses import dataclass, field
from typing import TypedDict

from bridgetypes.deal import board_deal
from bridgetypes.seats import Side
from score import duplicate

from .hand import HandJson, HandResult, run_hand
from .library import Library, Lineup, Team, TeamJson
from .parallel import boards


class MatchJson(TypedDict):
    board: int
    imps: int
    first: HandJson
    second: HandJson


class TeamStatsJson(TypedDict):
    team: TeamJson
    boards: int
    imps: int
    won: int
    lost: int
    tied: int
    winRate: float
    impsPerBoard: float
    declared: int
    made: int
    contracts: dict[str, int]
    calls: int
    unfound: int


class ReportJson(TypedDict):
    boards: int
    passedOut: int
    a: TeamStatsJson
    b: TeamStatsJson


@dataclass(frozen=True, slots=True)
class Match:
    board: int
    #: Team A North-South.
    first: HandResult
    #: Team A East-West.
    second: HandResult

    @property
    def imps(self) -> int:
        """Team A's IMPs on the board; team B's are the negative."""
        return duplicate.imps(self.first.score - self.second.score)

    def to_json(self) -> MatchJson:
        return MatchJson(
            board=self.board,
            imps=self.imps,
            first=self.first.to_json(),
            second=self.second.to_json(),
        )


def _match_board(lib: Library, seed: int, board: int, a: Team, b: Team) -> Match:
    deal, play_seed = board_deal(seed, board)
    return Match(
        board,
        run_hand(deal, Lineup(a, b), board, play_seed, lib),
        run_hand(deal, Lineup(b, a), board, play_seed, lib),
    )


def run_matches(
    n: int,
    a: Team,
    b: Team,
    seed: int = 1,
    library: Library | None = None,
    workers: int | None = 1,
    first: int = 1,
) -> Iterator[Match]:
    """Play `n` random deals at both tables from board `first`, yielding each
    board in order as it finishes. `workers` processes share the boards; None
    is one per core."""
    yield from boards(_match_board, (a, b), n, seed, first, library, workers)


@dataclass(slots=True)
class TeamStats:
    """What one team did across a match, at both tables."""

    team: Team
    imps: int = 0
    won: int = 0
    lost: int = 0
    tied: int = 0
    #: The contracts the team declared, as `4S`, `3NX`.
    contracts: Counter[str] = field(default_factory=Counter)
    declared: int = 0
    made: int = 0
    #: Calls the team made for want of a rule in its system.
    unfound: int = 0
    calls: int = 0

    @property
    def boards(self) -> int:
        return self.won + self.lost + self.tied

    @property
    def win_rate(self) -> float:
        """Boards won on IMPs, counting a tie as half."""
        return (self.won + self.tied / 2) / self.boards if self.boards else 0.0

    @property
    def imps_per_board(self) -> float:
        return self.imps / self.boards if self.boards else 0.0

    @property
    def make_rate(self) -> float:
        return self.made / self.declared if self.declared else 0.0

    def to_json(self) -> TeamStatsJson:
        return TeamStatsJson(
            team=self.team.to_json(),
            boards=self.boards,
            imps=self.imps,
            won=self.won,
            lost=self.lost,
            tied=self.tied,
            winRate=self.win_rate,
            impsPerBoard=self.imps_per_board,
            declared=self.declared,
            made=self.made,
            contracts=dict(self.contracts.most_common()),
            calls=self.calls,
            unfound=self.unfound,
        )


@dataclass(slots=True)
class Report:
    a: TeamStats
    b: TeamStats
    passed_out: int = 0
    boards: int = 0

    def add(self, m: Match) -> None:
        self.boards += 1
        imps = m.imps
        for stats, sign in ((self.a, 1), (self.b, -1)):
            stats.imps += sign * imps
            if imps == 0:
                stats.tied += 1
            elif sign * imps > 0:
                stats.won += 1
            else:
                stats.lost += 1
        for hand, a_side in ((m.first, Side.NS), (m.second, Side.EW)):
            self.passed_out += hand.contract is None
            self._tally(self.a, hand, a_side)
            self._tally(self.b, hand, a_side.other)

    def _tally(self, stats: TeamStats, hand: HandResult, ours: Side) -> None:
        for c in hand.bidding.calls:
            if c.seat.side == ours:
                stats.calls += 1
                stats.unfound += not c.choice.found
        contract, play = hand.contract, hand.play
        if contract is None or play is None or contract.declarer.side != ours:
            return
        stats.declared += 1
        stats.made += play.result >= 0
        stats.contracts[contract.text] += 1

    def summary(self, top: int = 8) -> str:
        lines = [f"{self.boards} board(s), {self.passed_out} table(s) passed out", ""]
        for s in (self.a, self.b):
            contracts = ", ".join(f"{c} {k}" for c, k in s.contracts.most_common(top))
            unfound = s.unfound / s.calls if s.calls else 0.0
            lines += [
                f"{s.team}",
                f"  {s.imps:+d} IMPs ({s.imps_per_board:+.2f}/board)"
                f"  won {s.won}  lost {s.lost}  tied {s.tied}  win rate {s.win_rate:.1%}",
                f"  declared {s.declared}, made {s.made} ({s.make_rate:.1%})",
                f"  contracts: {contracts or '-'}",
                f"  calls the system does not make: {s.unfound} of {s.calls} ({unfound:.1%})",
            ]
        return "\n".join(lines)

    def to_json(self) -> ReportJson:
        return ReportJson(
            boards=self.boards,
            passedOut=self.passed_out,
            a=self.a.to_json(),
            b=self.b.to_json(),
        )


def compare(
    n: int,
    a: Team,
    b: Team,
    seed: int = 1,
    library: Library | None = None,
    workers: int | None = 1,
) -> Report:
    """Play `n` boards between `a` and `b` and report how each did."""
    report = Report(TeamStats(a), TeamStats(b))
    for m in run_matches(n, a, b, seed, library, workers):
        report.add(m)
    return report
