"""Abstract auction state — what a rule is allowed to look at.

A rule never sees the literal path. It sees this: who is to call, what each
side has shown, whether there is a fit and in what, what is forcing, and
whether the opponents are in. That is deliberate. Guarding on semantic state
instead of on a path is what lets one rule serve every auction that arrives at
the same situation, instead of one rule per path.

Seats follow the site's convention (`src/components/bridge/docs/architecture.md`),
dealer is seat 0:

    seat 0  You (dealer)      seat 2  Partner
    seat 1  LHO               seat 3  RHO

Seats 0 and 2 are *our* partnership; 1 and 3 are the opponents. "Our" here
means the dealer's side, which is the side the graph is written from.

`shown[seat]` is the conjunction of every constraint that seat's own calls have
promised so far. A hand does not change during an auction, so this conjunction
must stay satisfiable — when it does not, no hand can reach the position and
the compiler reports it as an error rather than emitting an unreachable node.
That is the D2 invariant, enforced at compile time instead of audited after.
"""

from __future__ import annotations

from dataclasses import dataclass, field, replace
from enum import StrEnum

from .calls import Auction, Call, Kind
from .constraints import Constraint
from .hands import SUITS, hcp_ceiling_mask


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


@dataclass(frozen=True, slots=True)
class State:
    """Everything a rule may condition on."""

    auction: Auction

    #: Accumulated promise per seat, index 0-3.
    shown: tuple[Constraint, Constraint, Constraint, Constraint] = field(
        default=(Constraint.any(), Constraint.any(), Constraint.any(), Constraint.any())
    )

    #: Suit our side has agreed as trump, if any.
    agreed_trump: str | None = None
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
        """Is this a seat whose hand the graph describes?

        The graph is written from the dealer's side, so only those seats carry a
        `when` the matcher can evaluate. It is *not* the same question as "whose
        turn is it in the system" — both partnerships bid the same system, and
        every role below is computed relative to whichever seat is to call.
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
    def has_fit(self) -> bool:
        return self.agreed_trump is not None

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

        Its own accumulated promise, capped by the 40 HCP in the deck minus the
        floors the other three seats have shown. A coverage obligation is only
        meaningful over hands that can be dealt, so this — not the whole
        21,280-class universe — is what `cover` and `else` are measured against.
        """
        others = sum(self.shown[s].min_hcp() for s in range(4) if s != self.seat)
        return self.mine.mask() & hcp_ceiling_mask(max(0, 40 - others))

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
        shown[seat] = shown[seat].conjoin(promise)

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
        forces[side] = force
        askings[side] = asking
        if call.kind is not Kind.PASS:
            forces[1 - side] = Force.NONE
            askings[1 - side] = None

        return State(
            auction=self.auction.then(call),
            shown=(shown[0], shown[1], shown[2], shown[3]),
            agreed_trump=agreed_trump if agreed_trump is not None else self.agreed_trump,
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
        compile once and be referenced twice. Including the path is what forces
        a path-keyed corpus to physically copy the Stayman answers under every
        occurrence.

        A seat's promise is identified by its *mask* rather than its spelling,
        so two different ways of writing the same constraint also share.
        """
        standing = self.auction.last_bid()
        return (
            self.seat % 2,  # our side or theirs; absolute seat is irrelevant
            standing[0].rank if standing else None,
            (standing[1] - self.seat) % 2 if standing else None,  # whose contract
            self.auction.doubled_state(),
            self._trailing_passes(),
            standing is not None,  # has anyone bid? (settles the pass-out rule)
            self.shown[self.seat].mask(),
            self.shown[self.partner_seat].mask(),
            self.agreed_trump,
            self.suits[self.side],
            self.suits[1 - self.side],
            self.forces[self.side].value,
            self.askings[self.side],
            tuple(sorted(self.flags)),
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
