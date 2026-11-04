"""Double dummy: play when all four players see every card and play perfectly,
from DDS's solver (`dds3`)."""

from __future__ import annotations

from functools import lru_cache

import dds3

from bridgetypes.cards import Card
from bridgetypes.deck import HAND_SIZE
from bridgetypes.ranks import Rank
from bridgetypes.seats import Seat
from bridgetypes.suits import Strain, Suit
from playc.core.cards import Deal, deal_pbn
from playc.core.engine import Contract, View, Visibility

# DDS numbers suits spades first, strains spades to notrump, ranks 2 to 14, and
# seats N E S W, the order of `Seat`.
_SUITS = tuple(reversed(Suit))
_STRAINS = (*_SUITS, Strain.NOTRUMP)
_RANKS = tuple(Rank)


def _dds_suit(card: Card) -> int:
    return _SUITS.index(card.suit)


def _dds_rank(card: Card) -> int:
    return card.rank.order + 2


def _solve(hands: str, denom: Strain, first: Seat, trick: tuple[Card, ...] = ()) -> dict:
    """The best card for the seat to play, and the tricks it takes for its side.

    `first` led to the current trick, whose cards so far are `trick`.
    """
    played = [(_dds_suit(c), _dds_rank(c)) for c in trick]
    played += [(0, 0)] * (len(Seat) - 1 - len(played))
    args = {
        "trump": _STRAINS.index(denom),
        "first": first.order,
        "current_trick_suit": tuple(s for s, _ in played),
        "current_trick_rank": tuple(r for _, r in played),
    }
    result = dds3.solve_board_pbn(hands, solutions=1, **args)
    if result["score"][0] < 0:
        # Asked for one best card, DDS can answer with a negative score where
        # every card does equally well; asked for every card, it scores them.
        result = dds3.solve_board_pbn(hands, solutions=3, **args)
    return result


def declarer_tricks(deal: Deal, contract: Contract) -> int:
    """The tricks declarer takes in `contract` with perfect play all round."""
    return HAND_SIZE - _lead_tricks(deal_pbn(deal), contract.denom, contract.leader)


# Both tables of a board usually reach the same contract: the second asks the
# same question of the same cards. Only recent boards are worth remembering.
@lru_cache(maxsize=256)
def _lead_tricks(deal: str, denom: Strain, leader: Seat) -> int:
    """The most the side on lead takes."""
    return _solve(deal, denom, leader)["score"][0]


class DoubleDummySeat:
    """A seat that sees every card and plays one that does best for its side.

    Among cards that do equally well it plays the one DDS lists first, so it
    plays the same way every time.
    """

    visibility = Visibility.ALL

    def choose(self, view: View) -> Card:
        trick = view.current
        result = _solve(deal_pbn(view.hands), view.contract.denom, trick.leader, trick.cards)
        card = Card.of(_SUITS[result["suit"][0]], _RANKS[result["rank"][0] - 2])
        if card not in view.legal():
            raise AssertionError(f"DDS chose {card}, which {view.to_play} cannot play")
        return card
