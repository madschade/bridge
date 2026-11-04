"""`Rank`: a card's rank, two to ace, and what each is worth in HCP."""

from __future__ import annotations

from .suits import Letter


class Rank(Letter):
    """A card's rank. Members are listed lowest first: two to ace."""

    TWO = "2"
    THREE = "3"
    FOUR = "4"
    FIVE = "5"
    SIX = "6"
    SEVEN = "7"
    EIGHT = "8"
    NINE = "9"
    TEN = "T"
    JACK = "J"
    QUEEN = "Q"
    KING = "K"
    ACE = "A"

    @property
    def order(self) -> int:
        """Rank within a suit: two 0 to ace 12."""
        return _ORDER[self]

    @property
    def hcp(self) -> int:
        """High-card points: ace 4, king 3, queen 2, jack 1, the rest 0."""
        return _HCP.get(self, 0)

    @property
    def honour(self) -> bool:
        """Ten, jack, queen, king or ace."""
        return self.order >= Rank.TEN.order


_ORDER = {r: i for i, r in enumerate(Rank)}
_HCP = {Rank.ACE: 4, Rank.KING: 3, Rank.QUEEN: 2, Rank.JACK: 1}

#: The ranks that count HCP, highest first: ace, king, queen, jack.
POINT_RANKS: tuple[Rank, ...] = tuple(r for r in reversed(Rank) if r.hcp)
