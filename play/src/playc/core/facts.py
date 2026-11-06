"""The facts strategies are written in: what is true at a turn, never what to do.

Everything here is computed from a `View` alone, so a strategy can only ever
know what its visibility shows it. A fact carries no judgement: "the cards that
would win this trick" is a fact, "cover an honour with an honour" is a
decision, and decisions live in `.play` files.

Each name is registered here once. The parser accepts exactly these names, the
runtime evaluates exactly these, and the editor grammar is tested against them.

Seats are named from the point of view of the player choosing the card: `me`,
`partner`, `lho` (left-hand opponent), `rho`, plus `declarer` and `dummy`.
When declarer plays from dummy, `me` is declarer and `hand` is dummy's cards.
"""

from __future__ import annotations

from collections.abc import Callable
from typing import Literal, TypedDict

from bridgetypes.cards import DECK, Card
from bridgetypes.deal import Deal
from bridgetypes.deck import HAND_SIZE
from bridgetypes.ranks import Rank
from bridgetypes.rng import Rng
from bridgetypes.seats import Seat
from bridgetypes.suits import Suit

from .engine import View, beats

#: The ranks in order, two first: rank `i` is `_RANKS[i]`.
_RANKS = tuple(Rank)

# --- situations ------------------------------------------------------------

type Role = Literal["declarer", "defender"]
type Position = Literal[1, 2, 3, 4]
type Denom = Literal["trumps", "notrump"]
type Attribute = Literal["role", "position", "denom", "opening"]

ROLES: tuple[Role, ...] = ("declarer", "defender")
POSITIONS: tuple[Position, ...] = (1, 2, 3, 4)
DENOMS: tuple[Denom, ...] = ("trumps", "notrump")
#: The attributes of a turn.
ATTRIBUTES: tuple[Attribute, ...] = ("role", "position", "denom", "opening")


class Cell(TypedDict):
    """A turn's value of every attribute."""

    role: Role
    position: Position
    denom: Denom
    #: The opening lead.
    opening: bool


class On(TypedDict, total=False):
    """The attributes a situation constrains, and the value each must have;
    `{}` applies to every turn."""

    role: Role
    position: Position
    denom: Denom
    opening: bool


def situation(view: View) -> Cell:
    """This turn's value of every attribute."""
    declaring = view.player.side == view.contract.declarer.side
    position = POSITIONS[len(view.current.cards)]
    return Cell(
        role="declarer" if declaring else "defender",
        position=position,
        denom="notrump" if view.trump is None else "trumps",
        opening=not view.tricks and position == 1,
    )


def applies(on: On, cell: Cell) -> bool:
    """Does a situation that constrains `on` apply at a turn of `cell`?"""
    return all(on.get(a, cell[a]) == cell[a] for a in ATTRIBUTES)


def merged(a: On, b: On) -> On | None:
    """Both constraints at once; None when they want different values."""
    for name in ATTRIBUTES:
        x, y = a.get(name), b.get(name)
        if x is not None and y is not None and x != y:
            return None
    out = On(**a)
    out.update(b)
    return out


def possible(cell: Cell) -> bool:
    """Can a turn have exactly these attribute values? Only the opening lead is
    constrained: it is always a defender, leading."""
    if cell["opening"]:
        return cell["role"] == "defender" and cell["position"] == 1
    return True


# --- seats -----------------------------------------------------------------

SEAT_WORDS: dict[str, Callable[[View], Seat]] = {
    "me": lambda v: v.player,
    "partner": lambda v: v.player.partner,
    "lho": lambda v: v.player.lho,
    "rho": lambda v: v.player.rho,
    "declarer": lambda v: v.contract.declarer,
    "dummy": lambda v: v.contract.dummy,
}


def opponents(view: View) -> tuple[Seat, Seat]:
    return view.player.lho, view.player.rho


# --- what is known about the hidden cards ------------------------------------


def voids(view: View) -> dict[Seat, set[Suit]]:
    """The suits each seat has shown out of, by failing to follow."""
    out: dict[Seat, set[Suit]] = {s: set() for s in Seat}
    for t in (*view.tricks, view.current):
        for i, c in enumerate(t.cards[1:], start=1):
            if t.led is not None and c.suit != t.led:
                out[t.seat_of(i)].add(t.led)
    return out


def unseen(view: View) -> set[Card]:
    """Cards not yet played and in no hand this view shows."""
    gone = {c for _, c in view.played()} | {c for h in view.hands.values() for c in h}
    return {c for c in DECK if c not in gone}


def could_hold(view: View, seat: Seat) -> set[Card]:
    """The cards `seat` may hold: its hand if the view shows it, otherwise the
    unseen cards of every suit it has not shown out of."""
    if seat in view.hands:
        return set(view.hands[seat])
    shown_out = voids(view)[seat]
    return {c for c in unseen(view) if c.suit not in shown_out}


# --- card sets ---------------------------------------------------------------


def _visible(view: View, seat: Seat) -> set[Card]:
    return set(view.hands.get(seat, ()))


def _winner(view: View) -> set[Card]:
    w = view.current.winner(view.trump)
    return {w[1]} if w else set()


#: A set of cards known at this turn. `it`, the card being judged, is bound by
#: the runtime and so is not here.
SETS: dict[str, Callable[[View], set[Card]]] = {
    "legal": lambda v: set(v.legal()),
    "hand": lambda v: set(v.hand),
    "dummy": lambda v: _visible(v, v.contract.dummy),
    "played": lambda v: {c for _, c in v.played()},
    "unseen": unseen,
    "trick": lambda v: set(v.current.cards),
    "winner": _winner,
    "led-card": lambda v: set(v.current.cards[:1]),
    "ours": lambda v: _visible(v, v.player) | _visible(v, v.player.partner),
    "theirs": lambda v: set().union(*(_visible(v, s) for s in opponents(v))),
}


def _discards(view: View, seat: Seat) -> set[Card]:
    out = set()
    for t in (*view.tricks, view.current):
        for i, c in enumerate(t.cards[1:], start=1):
            if t.seat_of(i) == seat and c.suit not in (t.led, view.trump):
                out.add(c)
    return out


#: Sets of cards that belong to one seat: `played-by partner`.
SEAT_SETS: dict[str, Callable[[View, Seat], set[Card]]] = {
    # Its hand if the view shows it, otherwise the unseen cards of every suit
    # it has not shown out of.
    "possible": could_hold,
    "played-by": lambda v, seat: {c for s, c in v.played() if s == seat},
    # The cards it played first to a trick.
    "led-by": lambda v, seat: {
        t.cards[0] for t in (*v.tricks, v.current) if t.cards and t.leader == seat
    },
    # The cards it played to a trick of another suit, other than trumps.
    "discarded-by": _discards,
}


def heading(cards: set[Card], n: int) -> set[Card]:
    """The cards that head a run of at least `n` consecutive ranks in `cards`."""
    out = set()
    for c in cards:
        i = c.rank.order
        if i - n + 1 >= 0 and all(Card.of(c.suit, _RANKS[j]) in cards for j in range(i - n + 1, i)):
            out.add(c)
    return out


def masters(view: View, cards: set[Card]) -> set[Card]:
    """The cards that are the highest of their suit still unplayed, wherever
    the other cards are: in a hand the view shows, or unseen."""
    out = unseen(view).union(*(set(h) for h in view.hands.values()))
    return {c for c in cards if all(d.rank.order <= c.rank.order for d in out if d.suit == c.suit)}


def winning(view: View, cards: set[Card]) -> set[Card]:
    """The cards that would win the trick so far if played now. None when leading."""
    w = view.current.winner(view.trump)
    return {c for c in cards if w is not None and beats(c, w[1], view.trump)}


#: Filters that take no argument: `<cards> honours`.
PLAIN_FILTERS: dict[str, Callable[[View, set[Card]], set[Card]]] = {
    "honours": lambda v, cs: {c for c in cs if Rank(c[1]).honour},
    "masters": masters,
    "winning": winning,
}

#: Filters that take a suit (`in`, `not-in`), a set (`above`, `below`,
#: `except`) or a number (`heading`).
SUIT_FILTERS = ("in", "not-in")
SET_FILTERS = ("above", "below", "except")
NUMBER_FILTERS = ("heading",)


def above(cards: set[Card], other: set[Card]) -> set[Card]:
    """Cards higher than every card of their own suit in `other`."""
    return {c for c in cards if all(d.rank.order < c.rank.order for d in other if d.suit == c.suit)}


def below(cards: set[Card], other: set[Card]) -> set[Card]:
    """Cards lower than every card of their own suit in `other`."""
    return {c for c in cards if all(d.rank.order > c.rank.order for d in other if d.suit == c.suit)}


def picked(view: View, cards: set[Card], which: str, n: int) -> set[Card]:
    """The `n`th highest or lowest card, ranked by rank and then suit; or the
    `n`th earliest or latest played, of those that have been played."""
    if which in ("earliest", "latest"):
        order = [c for _, c in view.played() if c in cards]
        if which == "latest":
            order.reverse()
    else:
        order = sorted(
            cards, key=lambda c: (c.rank.order, c.suit.order), reverse=which == "highest"
        )
    return {order[n - 1]} if len(order) >= n else set()


#: Picks by rank, which keep a card from any set that holds one.
RANKED_PICKS = ("highest", "lowest")
PICKS = (*RANKED_PICKS, "earliest", "latest")


# --- suits -------------------------------------------------------------------


def _by_length(view: View, longest: bool, side_only: bool) -> Suit | None:
    """The longest or shortest suit in `hand` that holds a card; equal lengths
    go to the higher-ranking suit."""
    lengths = {s: sum(1 for c in view.hand if c.suit == s) for s in Suit}
    pool = [s for s in Suit if lengths[s] and not (side_only and s == view.trump)]
    if not pool:
        return None
    key = (lambda s: (lengths[s], s.order)) if longest else (lambda s: (-lengths[s], s.order))
    return max(pool, key=key)


SUITS_NAMED: dict[str, Callable[[View], Suit | None]] = {
    "led": lambda v: v.current.led,
    "trumps": lambda v: v.trump,
    "longest": lambda v: _by_length(v, True, False),
    "shortest": lambda v: _by_length(v, False, False),
    "longest-side": lambda v: _by_length(v, True, True),
    "shortest-side": lambda v: _by_length(v, False, True),
    "spades": lambda v: Suit.SPADES,
    "hearts": lambda v: Suit.HEARTS,
    "diamonds": lambda v: Suit.DIAMONDS,
    "clubs": lambda v: Suit.CLUBS,
}


# --- numbers -----------------------------------------------------------------


def _ours(view: View, seat: Seat) -> bool:
    return seat.side == view.player.side


def tricks_for(view: View, us: bool) -> int:
    declaring = view.player.side == view.contract.declarer.side
    return view.declarer_tricks if declaring == us else view.defender_tricks


NUMBERS: dict[str, Callable[[View], int]] = {
    "tricks-for-us": lambda v: tricks_for(v, True),
    "tricks-for-them": lambda v: tricks_for(v, False),
    "tricks-needed": lambda v: (
        v.contract.tricks_needed if _ours(v, v.contract.declarer) else 14 - v.contract.tricks_needed
    ),
    "tricks-left": lambda v: 13 - len(v.tricks),
    "trick": lambda v: len(v.tricks) + 1,
}


# --- conditions --------------------------------------------------------------


def _winner_seat(view: View) -> Seat | None:
    w = view.current.winner(view.trump)
    return w[0] if w else None


CONDITIONS: dict[str, Callable[[View], bool]] = {
    "partner-winning": lambda v: _winner_seat(v) == v.to_play.partner,
    "opponents-winning": lambda v: (w := _winner_seat(v)) is not None and w.side != v.to_play.side,
}

COMPARISONS: dict[str, Callable[[float, float], bool]] = {
    "=": lambda a, b: a == b,
    "!=": lambda a, b: a != b,
    "<": lambda a, b: a < b,
    "<=": lambda a, b: a <= b,
    ">": lambda a, b: a > b,
    ">=": lambda a, b: a >= b,
}


# --- imagining the unseen cards ----------------------------------------------


def sample_deal(view: View, rng: Rng, *, attempts: int = 1000) -> Deal:
    """One full set of remaining hands consistent with what the view shows.

    The seen hands are kept; the unseen cards go to the hidden seats, each
    getting as many as it still holds, and never a suit it has shown out of.
    Cards are dealt one by one, each to a hidden seat chosen in proportion to
    the room it has left, which is uniform over consistent deals when no seat
    has shown out. A dead end starts again.
    """
    hidden = [s for s in Seat if s not in view.hands]
    if not hidden:
        return dict(view.hands)
    played = view.played()
    cards_unseen = sorted(unseen(view), key=lambda c: c.order)
    room0 = {s: HAND_SIZE - sum(1 for p, _ in played if p == s) for s in hidden}
    shown_out = voids(view)

    for _ in range(attempts):
        cards = list(cards_unseen)
        rng.shuffle(cards)
        # The cards with the fewest possible homes first, so a void cannot be
        # left holding the last free slot.
        cards.sort(key=lambda c: sum(1 for s in hidden if c.suit not in shown_out[s]))
        room = dict(room0)
        out: dict[Seat, list[Card]] = {s: [] for s in hidden}
        for c in cards:
            homes = [s for s in hidden if room[s] and c.suit not in shown_out[s]]
            if not homes:
                break
            pick = rng.below(sum(room[s] for s in homes))
            for s in homes:
                pick -= room[s]
                if pick < 0:
                    out[s].append(c)
                    room[s] -= 1
                    break
        else:
            return {
                **view.hands,
                **{s: tuple(sorted(h, key=lambda c: c.order)) for s, h in out.items()},
            }
    raise RuntimeError("no deal is consistent with this view")
