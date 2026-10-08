"""Abstract auction state — what a rule is allowed to look at.

A rule never sees the literal path. It sees this: who is to call, what each
side has shown, whether there is a fit and in what, what is forcing, and
whether the opponents are in. That is deliberate. Guarding on semantic state
instead of on a path is what lets one rule serve every auction that arrives at
the same situation, instead of one rule per path.

Dealer is seat 0:

    seat 0  You (dealer)      seat 2  Partner
    seat 1  LHO               seat 3  RHO

Seats 0 and 2 are *our* partnership; 1 and 3 are the opponents. "Our" here
means the dealer's side, which is the side the graph is written from.

`shown[seat]` is the conjunction of every constraint that seat's own calls have
promised so far. A hand does not change during an auction, so this conjunction
must stay satisfiable — when it does not, no hand can reach the position and
the compiler reports it as an error rather than emitting an unreachable node.
"""

from __future__ import annotations

import hashlib
from dataclasses import dataclass, field, replace
from enum import StrEnum

from .calls import Auction, Call, Kind
from .constraints import Constraint
from .hands import SUITS, bounds, hcp_ceiling_mask, honour_ceiling_mask, min_hcp, min_honours


class Role(StrEnum):
    """Who the caller is in the developing auction."""

    DEALER = "dealer"  # nobody has bid; we are first to speak
    OPENER = "opener"  # we opened; this is a rebid
    RESPONDER = "responder"  # partner opened
    OVERCALLER = "overcaller"  # they opened; we are coming in
    ADVANCER = "advancer"  # partner overcalled or doubled
    OPPONENT = "opponent"  # not our side's turn


class Force(StrEnum):
    """The obligation partner's last call placed on us."""

    NONE = "none"
    INVITATIONAL = "invitational"
    FORCING = "forcing"  # must bid again
    GAME_FORCING = "game-forcing"  # must reach game
    SIGNOFF = "signoff"  # pass unless exceptional
    ASKING = "asking"  # a convention expects a specific answer


#: Each distinct hand mask seen in a sharing key, by a short fingerprint. A mask
#: is a 21,280-bit integer (2.7 KB); a key holding four of them per remembered
#: position costs gigabytes on a large system. The fingerprint is a hash of the
#: mask's bits, so it is the same in every worker process — which is what lets
#: node ids derived from keys agree across workers.
_MASK_IDS: dict[int, str] = {}


def intern_mask(mask: int) -> str:
    n = _MASK_IDS.get(mask)
    if n is None:
        raw = mask.to_bytes((mask.bit_length() + 7) // 8 or 1, "little")
        n = _MASK_IDS[mask] = hashlib.blake2b(raw, digest_size=12).hexdigest()
    return n


@dataclass(frozen=True, slots=True)
class State:
    """Everything a rule may condition on."""

    auction: Auction

    #: Accumulated promise per seat, index 0-3.
    shown: tuple[Constraint, Constraint, Constraint, Constraint] = field(
        default=(Constraint.any(), Constraint.any(), Constraint.any(), Constraint.any())
    )

    #: Suit each *side* has agreed as trump, if any, indexed by seat parity. Per
    #: side for the same reason as `suits`: one partnership agreeing spades says
    #: nothing about whether the other has a fit.
    fits: tuple[str | None, str | None] = (None, None)
    #: Suits each *side* has naturally shown length in, indexed by seat parity.
    #: Stored per side rather than as "ours"/"theirs" because both partnerships
    #: play the same system: what counts as our suit depends on which seat is to
    #: call, so it cannot be baked into the field.
    suits: tuple[tuple[str, ...], tuple[str, ...]] = ((), ())
    #: Obligation each *side* is under, indexed by seat parity. Held per side
    #: because a forcing bid binds the bidder's partner, not whoever happens to
    #: call next: between the two of them sits an opponent, whose pass must not
    #: dissolve the obligation and whose bid must.
    forces: tuple[Force, Force] = (Force.NONE, Force.NONE)
    #: Convention each side is awaiting an answer to, same reasoning.
    askings: tuple[str | None, str | None] = (None, None)
    #: Free-form flags a rule can test, set by rules (`sets fourth-suit`).
    flags: frozenset[str] = frozenset()

    # -- seat arithmetic ---------------------------------------------------

    @property
    def seat(self) -> int:
        return self.auction.seat

    @property
    def partner_seat(self) -> int:
        return (self.seat + 2) % 4

    @property
    def force(self) -> Force:
        """The obligation on the seat to call, from its own partner's last call."""
        return self.forces[self.seat % 2]

    @property
    def asking(self) -> str | None:
        return self.askings[self.seat % 2]

    @property
    def side(self) -> int:
        """Seat parity: 0 for the dealer's partnership, 1 for the other."""
        return self.seat % 2

    @property
    def is_dealer_side(self) -> bool:
        """Is the seat to call on the dealer's side?

        Decides only whether a node is labelled `system` or `opponent`. Both
        partnerships bid the same system, and every role below is computed
        relative to whichever seat is to call.
        """
        return self.side == 0

    @property
    def our_suits(self) -> tuple[str, ...]:
        """Suits the side to call has shown."""
        return self.suits[self.side]

    @property
    def their_suits(self) -> tuple[str, ...]:
        """Suits the other side has shown."""
        return self.suits[1 - self.side]

    @property
    def depth(self) -> int:
        return len(self.auction)

    # -- derived role ------------------------------------------------------

    @property
    def role(self) -> Role:
        """The role of the seat to call, from that seat's own point of view.

        Computed relative to `side`, not to the dealer, because both partnerships
        bid the same system: the seat facing its partner's opening is the responder
        whichever side of the table it sits on.
        """
        opened_by = self._opening_seat()
        if opened_by is None:
            return Role.DEALER
        if opened_by % 2 == self.side:
            # This side opened.
            return Role.OPENER if opened_by == self.seat else Role.RESPONDER
        # The other side opened; has this one come in yet?
        mine = [
            i
            for i, c in enumerate(self.auction.calls)
            if i % 2 == self.side and c.kind is not Kind.PASS
        ]
        if not mine:
            return Role.OVERCALLER
        return Role.OVERCALLER if mine[0] % 4 == self.seat else Role.ADVANCER

    def _opening_seat(self) -> int | None:
        for i, c in enumerate(self.auction.calls):
            if c.is_bid:
                return i % 4
        return None

    # -- what has been bid, and by whom ------------------------------------
    # A situation guard asks questions like "did partner open a one-level
    # major?", so these are the primitives it needs. All derived from the
    # auction, never stored.

    def opening_seat(self) -> int | None:
        """Seat of whoever made the first bid, or None if nobody has."""
        return self._opening_seat()

    def opening_call(self) -> Call | None:
        """The first bid of the auction."""
        for c in self.auction.calls:
            if c.is_bid:
                return c
        return None

    def last_bid_by(self, seat: int) -> Call | None:
        """That seat's most recent bid, ignoring passes and doubles."""
        for i in range(len(self.auction.calls) - 1, -1, -1):
            if i % 4 == seat and self.auction.calls[i].is_bid:
                return self.auction.calls[i]
        return None

    def bids_by(self, seat: int) -> tuple[Call, ...]:
        """Every bid that seat has made, in order."""
        return tuple(c for i, c in enumerate(self.auction.calls) if i % 4 == seat and c.is_bid)

    @property
    def contested(self) -> bool:
        other = 1 - self.side
        return any(
            c.kind is not Kind.PASS for i, c in enumerate(self.auction.calls) if i % 2 == other
        )

    # -- what partner / we have shown --------------------------------------

    @property
    def mine(self) -> Constraint:
        return self.shown[self.seat]

    @property
    def partners(self) -> Constraint:
        return self.shown[self.partner_seat]

    @property
    def agreed_trump(self) -> str | None:
        """The suit the side to call has agreed, if any."""
        return self.fits[self.side]

    @property
    def has_fit(self) -> bool:
        return self.agreed_trump is not None

    @property
    def partner_range(self) -> int:
        """The width of partner's shown HCP range. A limit bid (1NT, a raise, a
        minimum rebid) leaves it narrow, and only then can a question about the
        partnership be answered from it. With a suit agreed, a raise promised
        support points, not HCP: its HCP range is wide but it is still a limit
        bid, so the narrower of the two counts."""
        b = bounds(self.partners.mask())
        width = b.max_hcp - b.min_hcp
        if self.agreed_trump:
            lo, hi = b.sp_range(self.agreed_trump)
            width = min(width, hi - lo)
        return width

    @property
    def standing_level(self) -> int:
        sb = self.auction.last_bid()
        return sb[0].level if sb else 0

    @property
    def standing_strain(self) -> str | None:
        sb = self.auction.last_bid()
        return sb[0].strain if sb else None

    @property
    def we_own_contract(self) -> bool:
        sb = self.auction.last_bid()
        return sb is not None and sb[1] % 2 == self.seat % 2

    def dealable(self) -> int:
        """Hands this seat can actually hold, as a bitset.

        Its own accumulated promise, capped by what the deck leaves it: 40 HCP,
        four aces and four kings, less the floors the other three seats have
        shown. A coverage obligation is only meaningful over hands that can be
        dealt, so this — not the whole universe — is what `cover` and `else` are
        measured against. Opposite a Blackwood answer of one ace, no hand holds
        four.
        """
        # Each other seat's exact floor, read off its hands rather than its stated
        # range: what a seat has shown can imply more than any one call said.
        others = [self.shown[s].mask() for s in range(4) if s != self.seat]
        hcp = sum(min_hcp(m) for m in others)
        floors = [min_honours(m) for m in others]
        aces = sum(a for a, _ in floors)
        kings = sum(k for _, k in floors)
        return (
            self.mine.mask()
            & hcp_ceiling_mask(max(0, 40 - hcp))
            & honour_ceiling_mask(max(0, 4 - aces), max(0, 4 - kings))
        )

    # -- advancing ---------------------------------------------------------

    def after(
        self,
        call: Call,
        promise: Constraint,
        *,
        agreed_trump: str | None = None,
        shows_suit: str | None = None,
        force: Force = Force.NONE,
        asking: str | None = None,
        add_flags: frozenset[str] = frozenset(),
    ) -> State:
        """The state after `call` is made with the given promise."""
        seat = self.seat
        side = seat % 2
        shown = list(self.shown)
        # The mask is taken from both sides rather than rebuilt from the joined
        # terms: a promise can be narrower than its terms spell — the hands a
        # higher-priority call takes are not shown by this one — and so can what
        # the seat has already shown.
        joined = shown[seat].conjoin(promise)
        shown[seat] = Constraint(joined.terms, shown[seat].mask() & promise.mask())

        sides = [list(self.suits[0]), list(self.suits[1])]
        if shows_suit:
            target = sides[side]
            if shows_suit not in target:
                target.append(shows_suit)

        # This call places its obligation on *this* side — on partner, who speaks
        # next for it. A bid or a double by either seat of a side also disturbs the
        # other side's obligation; a pass leaves it standing, which is why
        # `1C P 1S P` still has opener facing a forcing bid.
        forces = list(self.forces)
        askings = list(self.askings)
        # A game force binds the partnership until game is bid: a later call
        # that sets a weaker obligation of its own — a natural rebid, a raise —
        # does not release it. A call that reaches game does, as does an asking
        # convention, which states its own obligation.
        if (
            self.forces[side] is Force.GAME_FORCING
            and not _reaches_game(call)
            and asking is None
            and force in (Force.NONE, Force.INVITATIONAL, Force.FORCING)
        ):
            force = Force.GAME_FORCING
        if force is Force.GAME_FORCING and _reaches_game(call):
            # Game is bid: the force has done its work, whatever the rule says.
            force = Force.NONE
        if force is Force.FORCING and asking is None and _reaches_game(call):
            # A one-round force asks for one more description; a bid that is
            # already game (or beyond) leaves nothing below game to describe in.
            # An ask — Blackwood, the Grand Slam Force — states its own
            # obligation, and is kept.
            force = Force.NONE
        if force is Force.INVITATIONAL and call.is_bid and call.level == _GAME_LEVEL[call.strain]:
            # A jump that an intervening bid has pushed onto game itself invites
            # nothing: it is the game. (Above game — a five-level slam try in a
            # major — the invitation stands.)
            force = Force.NONE
        forces[side] = force
        askings[side] = asking
        # Only an intervening *bid* cancels the other side's obligation or the
        # convention it has in progress. SAYC: over a double, bids keep their
        # meaning — a forcing bid is still forcing, Stayman is still Stayman.
        # A game force survives even a bid: their interference does not lower
        # the values that made game certain.
        if call.is_bid:
            if forces[1 - side] is not Force.GAME_FORCING:
                forces[1 - side] = Force.NONE
            askings[1 - side] = None

        fits = list(self.fits)
        if agreed_trump is not None:
            fits[side] = agreed_trump

        return State(
            auction=self.auction.then(call),
            shown=(shown[0], shown[1], shown[2], shown[3]),
            fits=(fits[0], fits[1]),
            suits=(tuple(sides[0]), tuple(sides[1])),
            forces=(forces[0], forces[1]),
            askings=(askings[0], askings[1]),
            flags=self.flags | add_flags,
        )

    # -- identity ----------------------------------------------------------

    def key(self) -> tuple:
        """Canonical *semantic* identity. Equal keys share a compiled subtree.

        Deliberately excludes the auction path. Two auctions that arrive at the
        same situation — same standing contract, same promises on the table,
        same fit and obligation — have the same continuations, so they must
        compile once and be referenced twice. Including the path would copy the
        Stayman answers, for example, under every auction that asks.

        A seat's promise is identified by its *mask* rather than its spelling,
        so two different ways of writing the same constraint also share.

        **Soundness.** Equal keys must have equal continuations — every later
        dispatch and every later rule, at every seat, the opponents' included.
        So the key holds everything any of those can read: all four seats'
        promises and both sides' obligations (relative to the seat to call), and
        the auction facts a situation guard reads (`dispatch_facts`). Leaving one
        out lets a subtree compiled for one auction be reused under another that
        means something different — a takeout double of clubs under a 2S opening.
        """
        standing = self.auction.last_bid()
        rel = [(self.seat + r) % 4 for r in range(4)]
        side, other = self.side, 1 - self.side
        return (
            self.seat % 2,  # our side or theirs; absolute seat is irrelevant
            standing[0].rank if standing else None,
            (standing[1] - self.seat) % 2 if standing else None,  # whose contract
            self.auction.doubled_state(),
            self._trailing_passes(),
            standing is not None,  # has anyone bid? (settles the pass-out rule)
            tuple(intern_mask(self.shown[s].mask()) for s in rel),
            (self.fits[side], self.fits[other]),
            (self.suits[side], self.suits[other]),
            (self.forces[side].value, self.forces[other].value),
            (self.askings[side], self.askings[other]),
            tuple(sorted(self.flags)),
            self.dispatch_facts(),
        )

    def competed(self, seat: int) -> int:
        """Non-pass calls by `seat` since the other side's first non-pass call."""
        calls = self.auction.calls
        entered = next(
            (i for i, c in enumerate(calls) if c.kind is not Kind.PASS and i % 2 != seat % 2),
            None,
        )
        if entered is None:
            return 0
        return sum(
            1
            for i in range(entered + 1, len(calls))
            if i % 4 == seat and calls[i].kind is not Kind.PASS
        )

    def partner_acted_since(self, seat: int) -> bool:
        """Has `seat`'s partner bid or doubled since `seat` last did?"""
        calls = self.auction.calls
        mine = [i for i, c in enumerate(calls) if i % 4 == seat and c.kind is not Kind.PASS]
        if not mine:
            return False
        partner = (seat + 2) % 4
        return any(
            calls[i].kind is not Kind.PASS
            for i in range(mine[-1] + 1, len(calls))
            if i % 4 == partner
        )

    def partner_bid_since(self, seat: int) -> bool:
        """Has `seat`'s partner made a *bid* since `seat` last bid or doubled?"""
        calls = self.auction.calls
        mine = [i for i, c in enumerate(calls) if i % 4 == seat and c.kind is not Kind.PASS]
        if not mine:
            return False
        partner = (seat + 2) % 4
        return any(calls[i].is_bid for i in range(mine[-1] + 1, len(calls)) if i % 4 == partner)

    def partner_bid_since_call(self, seat: int) -> bool:
        """Has `seat`'s partner bid since `seat`'s last call of any kind — a pass
        included? A bid this seat has yet to answer."""
        calls = self.auction.calls
        mine = [i for i in range(len(calls)) if i % 4 == seat]
        if not mine:
            return False
        partner = (seat + 2) % 4
        return any(calls[i].is_bid for i in range(mine[-1] + 1, len(calls)) if i % 4 == partner)

    def ran_from_double(self, seat: int) -> bool:
        """Was `seat`'s most recent bid a run from a double: made when the last
        bid was its own side's and the opponents had doubled it?"""
        calls = self.auction.calls
        mine = [i for i in range(len(calls)) if i % 4 == seat and calls[i].is_bid]
        if not mine:
            return False
        before = [(i, c) for i, c in enumerate(calls[: mine[-1]]) if c.kind is not Kind.PASS]
        if len(before) < 2:
            return False
        (di, dbl), (bi, bid) = before[-1], before[-2]
        return dbl.kind is Kind.DOUBLE and di % 2 != seat % 2 and bid.is_bid and bi % 2 == seat % 2

    def dispatch_facts(self) -> tuple:
        """The auction facts situation guards read, relative to the seat to call.

        Per seat: how many calls, how many since the opening, how many since its
        partner's first bid, its last bid, the kind of its last call. Per side:
        its most recent bid and which of its seats acted first. And who opened,
        with what. Nothing else about the path is observable to a guard.
        """
        calls = self.auction.calls
        opening = next((i for i, c in enumerate(calls) if c.is_bid), None)
        # A seat's first entry — bid or double — as `our-calls-since-partner-entered`
        # reads it. The two must agree, or the key would miss a fact a guard sees.
        first_bid = {
            s: next(
                (
                    i
                    for i, c in enumerate(calls)
                    if (c.is_bid or c.kind is Kind.DOUBLE) and i % 4 == s
                ),
                None,
            )
            for s in range(4)
        }

        def seat_facts(s: int) -> tuple:
            mine = [i for i in range(len(calls)) if i % 4 == s]
            partner_in = first_bid[(s + 2) % 4]
            last_bid = next((calls[i] for i in reversed(mine) if calls[i].is_bid), None)
            return (
                len(mine),
                self.competed(s),
                self.partner_acted_since(s),
                self.partner_bid_since(s),
                self.partner_bid_since_call(s),
                self.ran_from_double(s),
                sum(1 for i in mine if opening is not None and i > opening),
                sum(1 for i in mine if partner_in is not None and i > partner_in),
                last_bid,
                calls[mine[-1]].kind if mine else None,
            )

        def side_facts(side: int) -> tuple:
            theirs = [i for i in range(len(calls)) if i % 2 == side]
            last = next((calls[i] for i in reversed(theirs) if calls[i].is_bid), None)
            first = next((i for i in theirs if calls[i].kind is not Kind.PASS), None)
            return (last, None if first is None else (first - self.seat) % 4)

        return (
            None if opening is None else ((opening - self.seat) % 4, calls[opening]),
            tuple(seat_facts((self.seat + r) % 4) for r in range(4)),
            (side_facts(self.side), side_facts(1 - self.side)),
        )

    def _trailing_passes(self) -> int:
        n = 0
        for c in reversed(self.auction.calls):
            if c.kind is not Kind.PASS:
                break
            n += 1
        return n

    def describe(self) -> str:
        bits = [f"{self.role.value}@{self.seat}", f"d{self.depth}"]
        if self.agreed_trump:
            bits.append(f"fit={self.agreed_trump}")
        if self.force is not Force.NONE:
            bits.append(self.force.value)
        if self.asking:
            bits.append(f"asking={self.asking}")
        if self.contested:
            bits.append("contested")
        return " ".join(bits)


def initial() -> State:
    return State(auction=Auction())


def suits_other_than(*excluded: str | None) -> tuple[str, ...]:
    ex = {e for e in excluded if e}
    return tuple(s for s in SUITS if s not in ex)


def replace_state(st: State, **kw) -> State:
    return replace(st, **kw)


#: The lowest game level in each strain.
_GAME_LEVEL = {"N": 3, "H": 4, "S": 4, "C": 5, "D": 5}


def _reaches_game(call: Call) -> bool:
    return call.is_bid and call.level >= _GAME_LEVEL[call.strain]
