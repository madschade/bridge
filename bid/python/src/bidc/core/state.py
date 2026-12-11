"""`State`: a position, as a rule sees it (see Position in ARCHITECTURE.md).

Who is to call, what each seat has shown, each side's fit, suits, force and
question awaited, the standing contract, flags, and the tags guards read. Never
the literal calls.

The dealer is North, and "our" side is the dealer's: North-South.

`shown` is, per seat, every constraint its calls have shown, ANDed. `key()` is
everything the rest of the auction can depend on: positions with equal keys
share a subtree.
"""

from __future__ import annotations

import hashlib
from dataclasses import dataclass, replace

from bidc.core.hands.constraints.constraint import Constraint
from bidc.core.hands.masks import (
    bounds,
    hcp_ceiling_mask,
    honour_ceiling_mask,
    min_hcp,
    min_honours,
)
from bidc.core.lang.forces import Force
from bidc.core.lang.roles import Role
from bridgetypes.auction import Auction
from bridgetypes.by_seat import BySeat
from bridgetypes.by_side import BySide
from bridgetypes.calls import Bid, Call, Double
from bridgetypes.deck import DECK_HCP, PER_RANK
from bridgetypes.seats import Seat, Side

#: Each distinct hand mask seen in a sharing key, by a short fingerprint. A mask
#: is a 93,692-bit integer (about 12 KB), and a key holds four. The fingerprint
#: is a hash of the mask's bits, so it is the same in every worker process, and
#: so are the node ids made from keys.
_MASK_IDS: dict[int, str] = {}


def intern_mask(mask: int) -> str:
    n = _MASK_IDS.get(mask)
    if n is None:
        raw = mask.to_bytes((mask.bit_length() + 7) // 8 or 1, "little")
        n = _MASK_IDS[mask] = hashlib.blake2b(raw, digest_size=12).hexdigest()
    return n


# The state before the first call.
_NOTHING_SHOWN = BySeat(Constraint.any(), Constraint.any(), Constraint.any(), Constraint.any())
_NEITHER: BySide[str | None] = BySide(None, None)
_NO_SUITS: BySide[tuple[str, ...]] = BySide((), ())
_UNFORCED = BySide(Force.NONE, Force.NONE)


@dataclass(frozen=True, slots=True)
class State:
    """Everything a rule may condition on."""

    auction: Auction

    #: What each seat's calls have promised, ANDed.
    shown: BySeat[Constraint] = _NOTHING_SHOWN

    #: Suit each side has agreed as trump, if any. Per side for the same reason
    #: as `suits`: one partnership agreeing spades says nothing about whether the
    #: other has a fit.
    fits: BySide[str | None] = _NEITHER
    #: Suits each side has naturally shown length in. Stored per side rather
    #: than as "ours"/"theirs" because both partnerships play the same system:
    #: what counts as our suit depends on which seat is to call.
    suits: BySide[tuple[str, ...]] = _NO_SUITS
    #: Obligation each side is under. Held per side because a forcing bid binds
    #: the bidder's partner, not whoever happens to call next: between the two
    #: of them sits an opponent, whose pass must not dissolve the obligation and
    #: whose bid must.
    forces: BySide[Force] = _UNFORCED
    #: Convention each side is awaiting an answer to, same reasoning.
    askings: BySide[str | None] = _NEITHER
    #: Free-form flags a rule can test, set by rules (`sets fourth-suit`).
    flags: frozenset[str] = frozenset()
    #: Each call's tag (`@weak-two`), one per call of the auction: "" for a call
    #: whose rule has none, or has one no guard reads.
    tags: tuple[str, ...] = ()

    # -- seat arithmetic ---------------------------------------------------

    @property
    def seat(self) -> Seat:
        return self.auction.seat

    @property
    def partner_seat(self) -> Seat:
        return self.seat.partner

    @property
    def force(self) -> Force:
        """The obligation on the seat to call, from its own partner's last call."""
        return self.forces.of(self.side)

    @property
    def asking(self) -> str | None:
        return self.askings.of(self.side)

    @property
    def side(self) -> Side:
        return self.seat.side

    @property
    def is_dealer_side(self) -> bool:
        """Is the seat to call on the dealer's side?

        Decides only whether a node is labelled `system` or `opponent`. Both
        partnerships bid the same system, and every role below is computed
        relative to whichever seat is to call.
        """
        return self.side is self.auction.dealer.side

    @property
    def our_suits(self) -> tuple[str, ...]:
        """Suits the side to call has shown."""
        return self.suits.of(self.side)

    @property
    def their_suits(self) -> tuple[str, ...]:
        """Suits the other side has shown."""
        return self.suits.of(self.side.other)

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
        if opened_by.side is self.side:
            # This side opened.
            return Role.OPENER if opened_by is self.seat else Role.RESPONDER
        # The other side opened; has this one come in yet?
        ours = self.auction.actions_by(side=self.side)
        if not ours:
            return Role.OVERCALLER
        return Role.OVERCALLER if self.auction.seat_of(ours[0][0]) is self.seat else Role.ADVANCER

    def _opening_seat(self) -> Seat | None:
        opening = self.auction.opening()
        return None if opening is None else self.auction.seat_of(opening[0])

    # -- what has been bid, and by whom ------------------------------------
    # A situation guard asks questions like "did partner open a one-level
    # major?", so these are the primitives it needs. All derived from the
    # auction, never stored.

    def opening_seat(self) -> Seat | None:
        """Seat of whoever made the first bid, or None if nobody has."""
        return self._opening_seat()

    def opening_call(self) -> Bid | None:
        """The first bid of the auction."""
        opening = self.auction.opening()
        return None if opening is None else opening[1]

    def last_bid_by(self, seat: Seat) -> Bid | None:
        """That seat's most recent bid, ignoring passes and doubles."""
        bids = self.auction.bids_by(seat=seat)
        return bids[-1][1] if bids else None

    def opening_tag(self) -> str:
        """The tag of the first bid's rule, or ""."""
        opening = self.auction.opening()
        return "" if opening is None else self.tags[opening[0]]

    def last_bid_tag(self, seat: Seat) -> str:
        """The tag of the rule that made that seat's most recent bid, or ""."""
        bids = self.auction.bids_by(seat=seat)
        return self.tags[bids[-1][0]] if bids else ""

    def bids_by(self, seat: Seat) -> tuple[Bid, ...]:
        """Every bid that seat has made, in order."""
        return tuple(c for _, c in self.auction.bids_by(seat=seat))

    @property
    def contested(self) -> bool:
        return bool(self.auction.actions_by(side=self.side.other))

    # -- what partner / we have shown --------------------------------------

    @property
    def mine(self) -> Constraint:
        return self.shown.of(self.seat)

    @property
    def partners(self) -> Constraint:
        return self.shown.of(self.partner_seat)

    @property
    def agreed_trump(self) -> str | None:
        """The suit the side to call has agreed, if any."""
        return self.fits.of(self.side)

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
        width = b.hcp.hi - b.hcp.lo
        if self.agreed_trump:
            sp = b.sp.of(self.agreed_trump)
            width = min(width, sp.hi - sp.lo)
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
        return sb is not None and sb[1].side is self.side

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
        others = [shown.mask() for s, shown in self.shown.items() if s is not self.seat]
        hcp = sum(min_hcp(m) for m in others)
        floors = [min_honours(m) for m in others]
        aces = sum(a for a, _ in floors)
        kings = sum(k for _, k in floors)
        return (
            self.mine.mask()
            & hcp_ceiling_mask(max(0, DECK_HCP - hcp))
            & honour_ceiling_mask(max(0, PER_RANK - aces), max(0, PER_RANK - kings))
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
        tag: str = "",
    ) -> State:
        """The state after `call` is made with the given promise, by a rule
        tagged `tag`."""
        seat, side, other = self.seat, self.side, self.side.other
        # The mask is taken from both sides rather than rebuilt from the joined
        # terms: a promise can be narrower than its terms spell — the hands a
        # higher-priority call takes are not shown by this one — and so can what
        # the seat has already shown.
        mine = self.shown.of(seat)
        joined = mine.conjoin(promise)
        shown = self.shown.replace(seat, Constraint(joined.terms, mine.mask() & promise.mask()))

        suits = self.suits
        if shows_suit and shows_suit not in suits.of(side):
            suits = suits.replace(side, (*suits.of(side), shows_suit))

        # This call places its obligation on *this* side — on partner, who speaks
        # next for it. A bid or a double by either seat of a side also disturbs the
        # other side's obligation; a pass leaves it standing, which is why
        # `1C P 1S P` still has opener facing a forcing bid.
        # A game force binds the partnership until game is bid: a later call
        # that sets a weaker obligation of its own — a natural rebid, a raise —
        # does not release it. A call that reaches game does, as does an asking
        # convention, which states its own obligation.
        if (
            self.forces.of(side) is Force.GAME_FORCING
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
        if (
            force is Force.INVITATIONAL
            and isinstance(call, Bid)
            and call.level == call.strain.game_level
        ):
            # A jump that an intervening bid has pushed onto game itself invites
            # nothing: it is the game. (Above game — a five-level slam try in a
            # major — the invitation stands.)
            force = Force.NONE
        forces = self.forces.replace(side, force)
        askings = self.askings.replace(side, asking)
        # Only an intervening *bid* cancels the other side's obligation or the
        # convention it has in progress. SAYC: over a double, bids keep their
        # meaning — a forcing bid is still forcing, Stayman is still Stayman.
        # A game force survives even a bid: their interference does not lower
        # the values that made game certain.
        if isinstance(call, Bid):
            if forces.of(other) is not Force.GAME_FORCING:
                forces = forces.replace(other, Force.NONE)
            askings = askings.replace(other, None)

        fits = self.fits if agreed_trump is None else self.fits.replace(side, agreed_trump)

        return State(
            auction=self.auction.then(call),
            shown=shown,
            fits=fits,
            suits=suits,
            forces=forces,
            askings=askings,
            flags=self.flags | add_flags,
            tags=(*self.tags, tag),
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
        rel = [self.seat.after(r) for r in range(len(Seat))]
        side, other = self.side, self.side.other
        return (
            side,  # our side or theirs; absolute seat is irrelevant
            standing[0].rank if standing else None,
            standing[1].side is side if standing else None,  # whose contract
            self.auction.doubled_state(),
            self.auction.trailing_passes(),
            standing is not None,  # has anyone bid? (settles the pass-out rule)
            tuple(intern_mask(self.shown.of(s).mask()) for s in rel),
            (self.fits.of(side), self.fits.of(other)),
            (self.suits.of(side), self.suits.of(other)),
            (self.forces.of(side), self.forces.of(other)),
            (self.askings.of(side), self.askings.of(other)),
            tuple(sorted(self.flags)),
            self.dispatch_facts(),
        )

    def competed(self, seat: Seat) -> int:
        """Non-pass calls by `seat` since the other side's first non-pass call."""
        theirs = self.auction.actions_by(side=seat.side.other)
        if not theirs:
            return 0
        return len(self.auction.actions_by(seat=seat, after=theirs[0][0]))

    def partner_acted_since(self, seat: Seat) -> bool:
        """Has `seat`'s partner bid or doubled since `seat` last did?"""
        mine = self.auction.actions_by(seat=seat)
        if not mine:
            return False
        return bool(self.auction.actions_by(seat=seat.partner, after=mine[-1][0]))

    def partner_bid_since(self, seat: Seat) -> bool:
        """Has `seat`'s partner made a *bid* since `seat` last bid or doubled?"""
        mine = self.auction.actions_by(seat=seat)
        if not mine:
            return False
        return bool(self.auction.bids_by(seat=seat.partner, after=mine[-1][0]))

    def partner_bid_since_call(self, seat: Seat) -> bool:
        """Has `seat`'s partner bid since `seat`'s last call of any kind — a pass
        included? A bid this seat has yet to answer."""
        mine = self.auction.calls_by(seat=seat)
        if not mine:
            return False
        return bool(self.auction.bids_by(seat=seat.partner, after=mine[-1][0]))

    def ran_from_double(self, seat: Seat) -> bool:
        """Was `seat`'s most recent bid a run from a double: made when the last
        bid was its own side's and the opponents had doubled it?"""
        mine = self.auction.bids_by(seat=seat)
        if not mine:
            return False
        before = self.auction.actions_by(before=mine[-1][0])
        if len(before) < 2:
            return False
        (di, dbl), (bi, bid) = before[-1], before[-2]
        return (
            isinstance(dbl, Double)
            and self.auction.seat_of(di).side is not seat.side
            and isinstance(bid, Bid)
            and self.auction.seat_of(bi).side is seat.side
        )

    def dispatch_facts(self) -> tuple:
        """The auction facts situation guards read, relative to the seat to call.

        Per seat: how many calls, how many since the opening, how many since its
        partner's first bid, its last bid, the kind of its last call. Per side:
        its most recent bid and which of its seats acted first. And who opened,
        with what. The opening's tag and each seat's last bid's tag are added
        only when there is one, so a system whose guards read no tags keys its
        positions as if tags did not exist. Nothing else about the path is
        observable to a guard.
        """
        # Plain data only — counts, indices, segments — since a node's id is a
        # hash of this key's `repr`.
        auction = self.auction
        opening = auction.opening()

        def last_bid(bids: list[tuple[int, Bid]]) -> str | None:
            return bids[-1][1].segment if bids else None

        def seat_facts(s: Seat) -> tuple:
            mine = auction.calls_by(seat=s)
            # Partner's first entry, as `our-calls-since-partner-entered` reads
            # it. The two must agree, or the key would miss a fact a guard sees.
            partner_in = auction.entries_by(seat=s.partner)
            return (
                len(mine),
                self.competed(s),
                self.partner_acted_since(s),
                self.partner_bid_since(s),
                self.partner_bid_since_call(s),
                self.ran_from_double(s),
                len(auction.calls_by(seat=s, after=opening[0])) if opening else 0,
                len(auction.calls_by(seat=s, after=partner_in[0][0])) if partner_in else 0,
                last_bid(auction.bids_by(seat=s)),
                mine[-1][1].kind if mine else None,
                *_present(self.last_bid_tag(s)),
            )

        def relative(i: int) -> int:
            """Where the seat that made call `i` sits, clockwise from the seat to call."""
            return self.seat.steps_to(auction.seat_of(i))

        def side_facts(side: Side) -> tuple:
            first = auction.actions_by(side=side)
            return (
                last_bid(auction.bids_by(side=side)),
                None if not first else relative(first[0][0]),
            )

        return (
            None
            if opening is None
            else (relative(opening[0]), opening[1].segment, *_present(self.opening_tag())),
            tuple(seat_facts(self.seat.after(r)) for r in range(len(Seat))),
            (side_facts(self.side), side_facts(self.side.other)),
        )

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


def replace_state(st: State, **kw) -> State:
    return replace(st, **kw)


def _reaches_game(call: Call) -> bool:
    return isinstance(call, Bid) and call.level >= call.strain.game_level


def _present(tag: str) -> tuple[str, ...]:
    """A tag as a key fact: nothing when there is none."""
    return (tag,) if tag else ()
