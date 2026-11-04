"""Chicago: four deals scored as at rubber bridge, part-scores carried towards game."""

from __future__ import annotations

from dataclasses import dataclass

from bridgetypes.doubled import Doubled
from bridgetypes.seats import Seat, Side
from bridgetypes.suits import Strain
from bridgetypes.vulnerability import Vulnerability

from .duplicate import overtrick_score, penalty, slam_bonus, trick_score

DEALS = 4


@dataclass(frozen=True)
class Chicago:
    """A game in progress. North deals first; the deal passes to the left."""

    #: What each finished deal gave North-South; East-West got the negative.
    scores: tuple[int, ...] = ()
    #: Each side's part-scores towards game.
    parts: tuple[int, int] = (0, 0)

    @property
    def over(self) -> bool:
        return len(self.scores) == DEALS

    @property
    def deal(self) -> int:
        """The deal being played, 1 to 4."""
        if self.over:
            raise ValueError("the game is over")
        return len(self.scores) + 1

    @property
    def dealer(self) -> Seat:
        return Seat.NORTH.after(self.deal - 1)

    @property
    def vulnerability(self) -> Vulnerability:
        """Neither side on deal 1, the dealer's on deals 2 and 3, both on deal 4."""
        if self.deal == 1:
            return Vulnerability.NONE
        if self.deal == DEALS:
            return Vulnerability.ALL
        return Vulnerability(self.dealer.side.value)

    @property
    def total(self) -> int:
        """North-South's total; East-West's is its negative."""
        return sum(self.scores)

    def part(self, side: Side) -> int:
        return self.parts[0 if side is Side.NS else 1]

    def passed_out(self) -> Chicago:
        """A passed-out deal does not count: the same dealer deals again."""
        return self

    def record(
        self, level: int, denom: Strain, doubled: Doubled, declarer: Seat, tricks: int
    ) -> Chicago:
        """The game after declarer takes `tricks` in the contract."""
        denom, doubled, declarer = Strain(denom), Doubled(doubled), Seat(declarer)
        side = declarer.side
        vul = self.vulnerability.covers(declarer)
        need = level + 6
        parts = self.parts
        if tricks < need:
            points = -penalty(doubled, vul, need - tricks)
        else:
            below = trick_score(level, denom, doubled)
            points = below + 50 * doubled + slam_bonus(level, vul)
            points += overtrick_score(denom, doubled, vul, tricks - need)
            toward = self.part(side) + below
            if toward >= 100:
                points += 500 if vul else 300
                parts = (0, 0)
            else:
                if self.deal == DEALS:
                    points += 100
                parts = (toward, parts[1]) if side is Side.NS else (parts[0], toward)
        return Chicago((*self.scores, points if side is Side.NS else -points), parts)
