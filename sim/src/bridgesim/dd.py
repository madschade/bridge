"""Double dummy: play when all four players see every card and play perfectly,
from DDS's solver (`dds3`)."""

from __future__ import annotations

from functools import lru_cache

import dds3

from playc.cards import SEATS
from playc.engine import Contract, View, Visibility

RANKS = "AKQJT98765432"
#: DDS numbers strains spades, hearts, diamonds, clubs, notrump, and seats N E S W.
_STRAIN = {"S": 0, "H": 1, "D": 2, "C": 3, "N": 4}
_SUIT = "SHDC"
#: DDS's rank of a card: 2 to 14.
_RANK = {r: 14 - i for i, r in enumerate(RANKS)}
_RANK_CHAR = {v: k for k, v in _RANK.items()}


def pbn(hands: dict[str, tuple[str, ...]]) -> str:
    """The hands in PBN, North first: `N:AKQ.J2.T987.654 ...`."""

    def hand(cards: tuple[str, ...]) -> str:
        held = set(cards)
        return ".".join("".join(r for r in RANKS if s + r in held) for s in _SUIT)

    return "N:" + " ".join(hand(hands[s]) for s in SEATS)


def _solve(hands: str, denom: str, first: str, trick: tuple[str, ...] = ()) -> dict:
    """The best card for the seat to play, and the tricks it takes for its side.

    `first` led to the current trick, whose cards so far are `trick`.
    """
    played = [(_SUIT.index(c[0]), _RANK[c[1]]) for c in trick]
    played += [(0, 0)] * (3 - len(played))
    args = {
        "trump": _STRAIN[denom],
        "first": SEATS.index(first),
        "current_trick_suit": tuple(s for s, _ in played),
        "current_trick_rank": tuple(r for _, r in played),
    }
    result = dds3.solve_board_pbn(hands, solutions=1, **args)
    if result["score"][0] < 0:
        # Asked for one best card, DDS can answer with a negative score where
        # every card does equally well; asked for every card, it scores them.
        result = dds3.solve_board_pbn(hands, solutions=3, **args)
    return result


def declarer_tricks(deal: dict[str, tuple[str, ...]], contract: Contract) -> int:
    """The tricks declarer takes in `contract` with perfect play all round."""
    return 13 - _lead_tricks(pbn(deal), contract.denom, contract.leader)


# Both tables of a board usually reach the same contract: the second asks the
# same question of the same cards. Only recent boards are worth remembering.
@lru_cache(maxsize=256)
def _lead_tricks(deal: str, denom: str, leader: str) -> int:
    """The most the side on lead takes."""
    return _solve(deal, denom, leader)["score"][0]


class DoubleDummySeat:
    """A seat that sees every card and plays one that does best for its side.

    Among cards that do equally well it plays the one DDS lists first, so it
    plays the same way every time.
    """

    visibility = Visibility.ALL

    def choose(self, view: View) -> str:
        trick = view.current
        result = _solve(pbn(view.hands), view.contract.denom, trick.leader, trick.cards)
        card = _SUIT[result["suit"][0]] + _RANK_CHAR[result["rank"][0]]
        if card not in view.legal():
            raise AssertionError(f"DDS chose {card}, which {view.to_play} cannot play")
        return card
