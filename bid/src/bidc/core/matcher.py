"""Matching `on` guards against the auction state.

A guard is a comma-separated conjunction of clauses, each one of the conditions
registered here (`SITUATION`), or `not` and one that binds nothing. Clauses are
matched in order and may bind a variable (`as M`), so a later clause can refer
to an earlier binding — `other-major as X` needs a major already bound.

`compile_guard` resolves each clause to its condition once, and
`Matcher.match` tests the result at a position.
"""

from __future__ import annotations

from collections.abc import Callable, Sequence
from dataclasses import dataclass

from bidc.core.lang.call_classes import is_class
from bidc.core.lang.errors import Loc, SourceError
from bidc.core.lang.forces import Force
from bidc.core.lang.guard import Guard
from bidc.core.lang.roles import ROLES, Role
from bridgetypes.calls import DOUBLE, PASS, REDOUBLE, Bid, Call
from bridgetypes.doubled import Doubled
from bridgetypes.seats import Seat
from bridgetypes.suits import Strain, Suit

from .conditions import Condition, Conditions, Slot, compare, is_tag
from .state import State

#: Every condition an `on` guard can test.
SITUATION = Conditions()
CLASS, VAR, COUNT, WORD = Slot.CLASS, Slot.VAR, Slot.COUNT, Slot.WORD


class Matcher:
    """Evaluates a guard against a state, collecting bindings as it goes."""

    def __init__(self, st: State) -> None:
        self.st = st
        self.bindings: dict[str, str] = {}
        # Facts of the state that many clauses read, worked out once per state
        # rather than once per clause: one matcher tests every guard at a position.
        self._role: Role | None = None
        self._contested: bool | None = None

    @property
    def role(self) -> Role:
        if self._role is None:
            self._role = self.st.role
        return self._role

    @property
    def contested(self) -> bool:
        if self._contested is None:
            self._contested = self.st.contested
        return self._contested

    # -- entry --

    def match(self, tests: Sequence[Test]) -> dict[str, str] | None:
        """Bindings if every clause of a compiled guard holds, else None."""
        self.bindings = {}
        for test in tests:
            if not test.holds(self):
                return None
        return dict(self.bindings)

    def holds(self, words: Sequence[str], loc: Loc | None) -> bool:
        """One clause of a rule's `if`: a condition that binds nothing."""
        found = SITUATION.find(list(words), loc)
        if found is None:
            raise SourceError(
                loc,
                f"unknown `if` condition {' '.join(words)!r}",
                f"known conditions: {', '.join(vocabulary())}, or the forms "
                "A == B, A != B and, comparing suit rank, A < B / A > B / A <= B / A >= B",
            )
        condition, args = found
        if Slot.VAR in condition.pattern:
            raise SourceError(
                loc,
                f"`if {' '.join(words)}`: an `if` cannot bind a name",
                "bind it in the situation's `on`",
            )
        return condition.test(self, *args)

    # -- roles --

    @SITUATION("anyone")
    def _anyone(self) -> bool:
        return True

    # -- contest --

    @SITUATION("uncontested")
    def _uncontested(self) -> bool:
        return not self.contested

    # The other side has made no *bid* — a double or redouble is allowed. SAYC:
    # bids keep their meaning over a double, so a constructive structure written
    # for an uncontested auction still applies after one.
    @SITUATION("no-intervening-bid")
    def _no_intervening_bid(self) -> bool:
        return not self.st.auction.bids_by(side=self.st.side.other)

    @SITUATION("contested")
    def _contested_(self) -> bool:
        return self.contested

    @SITUATION("intervening-bid")
    def _intervening_bid(self) -> bool:
        return bool(self.st.auction.bids_by(side=self.st.side.other))

    # -- what partner's opening was, binding its suit --

    @SITUATION("partner-opened", CLASS, "as", VAR)
    def _partner_opened_as(self, cls: str, var: str) -> bool:
        return self._opened(cls, var, by_partner=True)

    @SITUATION("partner-opened", CLASS)
    def _partner_opened(self, cls: str) -> bool:
        return self._opened(cls, None, by_partner=True)

    @SITUATION("we-opened", CLASS, "as", VAR)
    def _we_opened_as(self, cls: str, var: str) -> bool:
        return self._opened(cls, var, by_partner=False)

    @SITUATION("we-opened", CLASS)
    def _we_opened(self, cls: str) -> bool:
        return self._opened(cls, None, by_partner=False)

    # -- the standing contract --

    # Whose contract is standing. `contested` cannot say this: it is true for the
    # rest of the auction once the opponents have bid anything, including when
    # they have since gone quiet and our side has bid over them.
    @SITUATION("we-own-contract")
    def _we_own_contract(self) -> bool:
        return self.st.we_own_contract

    @SITUATION("they-own-contract")
    def _they_own_contract(self) -> bool:
        return self.st.auction.last_bid() is not None and not self.st.we_own_contract

    # The width of partner's shown range: narrow after a limit bid.
    @SITUATION("partner-range", COUNT)
    def _partner_range(self, count: str) -> bool:
        return compare(self.st.partner_range, count)

    # Passes since the last call that was not one. Two after a bid is the
    # pass-out seat: passing here ends the auction, which is what makes balancing
    # a different decision from passing with the auction live.
    @SITUATION("trailing-passes", COUNT)
    def _trailing_passes(self, count: str) -> bool:
        return compare(self.st.auction.trailing_passes(), count)

    # Neither doubled nor redoubled. A doubled contract is a different decision —
    # stand it, escape, or redouble — from one nobody has challenged.
    @SITUATION("undoubled")
    def _undoubled(self) -> bool:
        return self.st.auction.doubled_state() is Doubled.UNDOUBLED

    @SITUATION("doubled")
    def _doubled(self) -> bool:
        return self.st.auction.doubled_state() is Doubled.DOUBLED

    @SITUATION("redoubled")
    def _redoubled(self) -> bool:
        return self.st.auction.doubled_state() is Doubled.REDOUBLED

    # Partner made the standing bid: the contract on the table is partner's, not
    # ours or our side's in general.
    @SITUATION("partner-contract")
    def _partner_contract(self) -> bool:
        sb = self.st.auction.last_bid()
        return sb is not None and sb[1] is self.st.partner_seat

    # This seat made the standing bid.
    @SITUATION("my-contract")
    def _my_contract(self) -> bool:
        sb = self.st.auction.last_bid()
        return sb is not None and sb[1] is self.st.seat

    @SITUATION("contract-suit")
    def _contract_suit(self) -> bool:
        sb = self.st.auction.last_bid()
        return sb is not None and sb[0].strain is not Strain.NOTRUMP

    @SITUATION("contract-notrump")
    def _contract_notrump(self) -> bool:
        sb = self.st.auction.last_bid()
        return sb is not None and sb[0].strain is Strain.NOTRUMP

    # The strain of the standing bid, notrump included: what a new bid has to
    # outrank, and so whether it is the cheapest bid or a jump.
    @SITUATION("contract", "as", VAR)
    def _contract_as(self, var: str) -> bool:
        sb = self.st.auction.last_bid()
        return sb is not None and self._bind(var, sb[0].strain)

    # Game is a different height in each strain — 3NT, four of a major, five of a
    # minor — so `level` cannot express it. This can: it is the question "has
    # the contract reached a game bonus?", which is what decides whether there is
    # anything left to invite.
    @SITUATION("at-game")
    def _at_game(self) -> bool:
        sb = self.st.auction.last_bid()
        return sb is not None and sb[0].level >= sb[0].strain.game_level

    @SITUATION("below-game")
    def _below_game(self) -> bool:
        sb = self.st.auction.last_bid()
        return sb is None or sb[0].level < sb[0].strain.game_level

    @SITUATION("level", COUNT)
    def _level(self, count: str) -> bool:
        return compare(self.st.standing_level, count)

    # -- what they did --

    @SITUATION("they-opened")
    def _they_opened_any(self) -> bool:
        return self._they_opened("any", None)

    @SITUATION("they-opened", CLASS)
    def _they_opened_class(self, cls: str) -> bool:
        return self._they_opened(cls, None)

    @SITUATION("they-opened", CLASS, "as", VAR)
    def _they_opened_as(self, cls: str, var: str) -> bool:
        return self._they_opened(cls, var)

    # The suit an opponent has shown, and how they came in. Needed because
    # competing is a different system from responding: the same hand bids
    # differently over a takeout double than over a natural overcall.
    @SITUATION("they-doubled")
    def _they_doubled(self) -> bool:
        # A double can only act on an opponent's bid, so "they doubled" means the
        # standing bid is *ours* and carries a double. `we_own_contract` is what
        # makes the double theirs.
        return self.st.auction.doubled_state() is Doubled.DOUBLED and self.st.we_own_contract

    @SITUATION("they-overcalled")
    def _they_overcalled_any(self) -> bool:
        return self._they_overcalled(None)

    @SITUATION("they-overcalled", "as", VAR)
    def _they_overcalled_as(self, var: str) -> bool:
        return self._they_overcalled(var)

    # Its own condition, because `they-overcalled as T` matches suits only: a
    # variable bound to "N" would be substituted into a constraint as a metric by
    # that name. A notrump overcall needs its own condition so that some
    # situation still describes what follows it.
    @SITUATION("they-overcalled-notrump")
    def _they_overcalled_notrump(self) -> bool:
        opener = self.st.opening_seat()
        if opener is None or opener.side is not self.st.side:
            return False
        call = self._their_last_bid()
        return call is not None and call.strain is Strain.NOTRUMP

    # How many suits they have shown naturally.
    @SITUATION("their-suits", COUNT)
    def _their_suits_count(self, count: str) -> bool:
        return compare(len(self.st.suits.of(self.st.side.other)), count)

    # Whether they have shown this suit naturally.
    @SITUATION("they-showed", WORD)
    def _they_showed(self, suit: str) -> bool:
        return suit.upper() in self.st.suits.of(self.st.side.other)

    # The suit they are bidding now: the strain of their most recent bid, which
    # is the suit a double or a competitive bid is aimed at. When they went back
    # to an earlier suit (1S .. 2C .. 2D .. 2S) that is spades, not the last new
    # suit. After a notrump bid, the last suit they showed.
    @SITUATION("their-suit", "as", VAR)
    def _their_suit(self, var: str) -> bool:
        if not self.st.their_suits:
            return False
        last = self._their_last_bid()
        if last is not None and last.strain is not Strain.NOTRUMP:
            return self._bind(var, last.strain)
        return self._bind(var, self.st.their_suits[-1])

    # -- bids made --

    # partner's most recent bid
    @SITUATION("partner-bid", CLASS, "as", VAR)
    def _partner_bid_as(self, cls: str, var: str) -> bool:
        return self._bid_by(self.st.partner_seat, cls, var)

    @SITUATION("partner-bid", CLASS)
    def _partner_bid(self, cls: str) -> bool:
        return self._bid_by(self.st.partner_seat, cls, None)

    # our own previous bid
    @SITUATION("we-bid", CLASS, "as", VAR)
    def _we_bid_as(self, cls: str, var: str) -> bool:
        return self._bid_by(self.st.seat, cls, var)

    @SITUATION("we-bid", CLASS)
    def _we_bid(self, cls: str) -> bool:
        return self._bid_by(self.st.seat, cls, None)

    @SITUATION("we-have-bid")
    def _we_have_bid(self) -> bool:
        return self.st.last_bid_by(self.st.seat) is not None

    # Has this seat bid yet? Without this, "partner opened a minor" is still true
    # at responder's *second* turn, so one rule set would try to apply where none
    # of its calls is even legal any more.
    @SITUATION("our-first-call")
    def _our_first_call(self) -> bool:
        return self.st.last_bid_by(self.st.seat) is None

    # -- turns --

    # How many calls this seat has made. A rebid structure belongs to a specific
    # turn: applying "opener's second call" at the third, where the hand is
    # already limited by the second, makes every rule contradict what the seat
    # has shown.
    @SITUATION("our-calls", COUNT)
    def _our_calls(self, count: str) -> bool:
        return compare(self._calls_by(self.st.seat), count)

    # How many calls this seat has made since the opening bid. A dealer who
    # passed before anyone opened has called once but has not yet had a chance to
    # act over the opening, so `our-calls` cannot tell "coming in over their
    # opening" from "a later turn" for that seat. This can.
    @SITUATION("our-calls-since-opening", COUNT)
    def _our_calls_since_opening(self, count: str) -> bool:
        opening = self.st.auction.opening()
        if opening is None:
            return False
        n = len(self.st.auction.calls_by(seat=self.st.seat, after=opening[0]))
        return compare(n, count)

    # How many calls this seat has made since partner first came in — a bid or a
    # double; for an advancer, the overcall or takeout double. An advancer who
    # passed before partner came in has called once but not yet answered;
    # `our-first-turn` cannot see the difference. Measured from partner's first
    # entry, not the latest, so the first answer is not offered again each time
    # partner bids on.
    @SITUATION("our-calls-since-partner-entered", COUNT)
    def _our_calls_since_partner_entered(self, count: str) -> bool:
        entered = self.st.auction.entries_by(seat=self.st.partner_seat)
        if not entered:
            return False
        n = len(self.st.auction.calls_by(seat=self.st.seat, after=entered[0][0]))
        return compare(n, count)

    # How many calls partner has made. Needed to tell "partner rebid a suit" from
    # "partner's only bid was an artificial opening": 2C says nothing about
    # clubs, but `partner-bid suit as R` reads the call, not what it promised,
    # and would hand back C.
    @SITUATION("partner-calls", COUNT)
    def _partner_calls(self, count: str) -> bool:
        return compare(self._calls_by(self.st.partner_seat), count)

    # No call at all from this seat — not even a pass. A seat that has already
    # passed has limited its hand, so a response structure that promises 8+
    # cannot apply there.
    @SITUATION("our-first-turn")
    def _our_first_turn(self) -> bool:
        return self._calls_by(self.st.seat) == 0

    # This seat has made a call other than pass: bid, doubled or redoubled. A
    # seat that has only passed has declined its chance, and in SAYC it stays out
    # (balancing in the pass-out seat aside).
    @SITUATION("we-have-acted")
    def _we_have_acted(self) -> bool:
        return self._seat_acted()

    # The converse, for a seat that has had a turn: every call it has made is a
    # pass.
    @SITUATION("only-passed")
    def _only_passed(self) -> bool:
        return self._calls_by(self.st.seat) > 0 and not self._seat_acted()

    # Bids and doubles this seat has made since the other side first came in
    # (bid or doubled). For the opening side that is since the overcall; for the
    # defenders, since the opening. Zero means this seat's first competitive
    # decision is still to come.
    @SITUATION("competed", COUNT)
    def _competed(self, count: str) -> bool:
        return compare(self.st.competed(self.st.seat), count)

    # Partner has bid or doubled since this seat last did.
    @SITUATION("partner-acted-since-me")
    def _partner_acted_since_me(self) -> bool:
        return self.st.partner_acted_since(self.st.seat)

    # Partner has made a bid since this seat last bid or doubled — new
    # information about partner's hand. A double repeats a judgement rather than
    # adding one.
    @SITUATION("partner-bid-since-me")
    def _partner_bid_since_me(self) -> bool:
        return self.st.partner_bid_since(self.st.seat)

    # Partner has bid since this seat last called, a pass included: a bid this
    # seat has not yet answered.
    @SITUATION("partner-bid-since-my-call")
    def _partner_bid_since_my_call(self) -> bool:
        return self.st.partner_bid_since_call(self.st.seat)

    # Partner's last bid ran from a double of our side's contract.
    @SITUATION("partner-ran")
    def _partner_ran(self) -> bool:
        return self.st.ran_from_double(self.st.partner_seat)

    # -- last calls --

    # A double is not a bid, so `partner-bid` never sees one — and a negative
    # double is forcing, which makes answering it mandatory.
    @SITUATION("partner-doubled")
    def _partner_doubled(self) -> bool:
        return self._last_call_by(self.st.partner_seat) == DOUBLE

    @SITUATION("partner-redoubled")
    def _partner_redoubled(self) -> bool:
        return self._last_call_by(self.st.partner_seat) == REDOUBLE

    # Partner's last call was a pass: partner has said nothing since.
    @SITUATION("partner-passed")
    def _partner_passed(self) -> bool:
        return self._last_call_by(self.st.partner_seat) == PASS

    # Our own last call was a double: what to do after it stands, is redoubled,
    # is run from, or is taken out by partner.
    @SITUATION("we-doubled")
    def _we_doubled(self) -> bool:
        return self._last_call_by(self.st.seat) == DOUBLE

    # -- fit --

    @SITUATION("fit", "as", VAR)
    def _fit_as(self, var: str) -> bool:
        return self.st.agreed_trump is not None and self._bind(var, self.st.agreed_trump)

    @SITUATION("fit")
    def _fit(self) -> bool:
        return self.st.has_fit

    @SITUATION("no-fit")
    def _no_fit(self) -> bool:
        return not self.st.has_fit

    # -- derived suits --

    @SITUATION("other-major", "as", VAR)
    def _other_major(self, var: str) -> bool:
        return self._other(var, tuple(s for s in Suit if s.is_major))

    @SITUATION("other-minor", "as", VAR)
    def _other_minor(self, var: str) -> bool:
        return self._other(var, tuple(s for s in Suit if s.is_minor))

    # -- obligations --

    @SITUATION("forcing")
    def _forcing(self) -> bool:
        return self.st.force in (Force.FORCING, Force.GAME_FORCING)

    @SITUATION("game-forcing")
    def _game_forcing(self) -> bool:
        return self.st.force is Force.GAME_FORCING

    @SITUATION("invitational")
    def _invitational(self) -> bool:
        return self.st.force is Force.INVITATIONAL

    @SITUATION("not-forcing")
    def _not_forcing(self) -> bool:
        return self.st.force not in (Force.FORCING, Force.GAME_FORCING)

    # No obligation of any kind. `not-forcing` is also true of an invitation, so
    # it cannot tell opener's simple raise from his jump raise — and those call
    # for different answers.
    @SITUATION("unforced")
    def _unforced(self) -> bool:
        return self.st.force is Force.NONE

    # The other side's obligations. A side whose last call forces, or asks a
    # question, has not chosen its contract: it will not play where it is, so
    # there is nothing yet to compete against or double.
    @SITUATION("they-forcing")
    def _they_forcing_(self) -> bool:
        return self._they_forcing()

    @SITUATION("they-not-forcing")
    def _they_not_forcing(self) -> bool:
        return not self._they_forcing()

    # Their last bid asks partner a question (Stayman, a transfer), so its strain
    # is not a suit they hold. `as` binds that strain: the suit a lead-directing
    # double names.
    @SITUATION("they-asking")
    def _they_asking(self) -> bool:
        return self.st.askings.of(self.st.side.other) is not None

    @SITUATION("they-asking", "as", VAR)
    def _they_asking_as(self, var: str) -> bool:
        if self.st.askings.of(self.st.side.other) is None:
            return False
        last = self._their_last_bid()
        return (
            last is not None and last.strain is not Strain.NOTRUMP and self._bind(var, last.strain)
        )

    @SITUATION("asking", WORD)
    def _asking_named(self, name: str) -> bool:
        return self.st.asking == name

    @SITUATION("asking")
    def _asking(self) -> bool:
        return self.st.asking is not None

    # -- misc --

    @SITUATION("flag", WORD)
    def _flag(self, name: str) -> bool:
        return name in self.st.flags

    @SITUATION("depth", COUNT)
    def _depth(self, count: str) -> bool:
        return compare(self.st.depth, count)

    # -- helpers --

    def _bind(self, var: str, value: str) -> bool:
        existing = self.bindings.get(var)
        if existing is not None and existing != value:
            return False
        self.bindings[var] = value
        return True

    def _opened(self, cls: str, var: str | None, *, by_partner: bool) -> bool:
        seat = self.st.opening_seat()
        if seat is None:
            return False
        want = self.st.partner_seat if by_partner else self.st.seat
        if seat != want:
            return False
        call = self.st.opening_call()
        if call is None or not _names(cls, call, self.st.opening_tag()):
            return False
        return self._bind(var, call.strain) if var else True

    def _bid_by(self, seat: Seat, cls: str, var: str | None) -> bool:
        call = self.st.last_bid_by(seat)
        if call is None or not _names(cls, call, self.st.last_bid_tag(seat)):
            return False
        return self._bind(var, call.strain) if var else True

    def _they_opened(self, cls: str, var: str | None) -> bool:
        seat = self.st.opening_seat()
        if seat is None or seat.side is self.st.side:
            return False
        call = self.st.opening_call()
        if call is None or not _names(cls, call, self.st.opening_tag()):
            return False
        return self._bind(var, call.strain) if var else True

    def _they_overcalled(self, var: str | None) -> bool:
        """An opponent bid a *suit* after our side opened.

        Suit only: a notrump overcall is a different situation, and a variable
        bound to "N" would be substituted into a constraint as a metric named N.
        """
        opener = self.st.opening_seat()
        if opener is None or opener.side is not self.st.side:
            return False
        call = self._their_last_bid()
        if call is None or call.strain is Strain.NOTRUMP:
            return False
        return self._bind(var, call.strain) if var else True

    def _other(self, var: str, pair: tuple[Suit, ...]) -> bool:
        """Bind `var` to the one of `pair` not already bound."""
        taken = {v for v in self.bindings.values() if v in pair}
        if len(taken) != 1:
            return False
        other = next(s for s in pair if s not in taken)
        return self._bind(var, other)

    def _calls_by(self, seat: Seat) -> int:
        """How many calls that seat has made, passes included."""
        return len(self.st.auction.calls_by(seat=seat))

    def _seat_acted(self) -> bool:
        return bool(self.st.auction.actions_by(seat=self.st.seat))

    def _their_last_bid(self) -> Bid | None:
        """The other side's most recent bid."""
        bids = self.st.auction.bids_by(side=self.st.side.other)
        return bids[-1][1] if bids else None

    def _they_forcing(self) -> bool:
        other = self.st.side.other
        return (
            self.st.forces.of(other) in (Force.FORCING, Force.GAME_FORCING)
            or self.st.askings.of(other) is not None
        )

    def _last_call_by(self, seat: Seat) -> Call | None:
        """That seat's most recent call, or None if it has not called."""
        mine = self.st.auction.calls_by(seat=seat)
        return mine[-1][1] if mine else None


def _names(cls: str, call: Bid, tag: str) -> bool:
    """Is `call`, made by a rule tagged `tag`, what a guard's `cls` names: a
    call class, or a tag?"""
    if is_tag(cls):
        return tag == cls[1:]
    return is_class(call, cls)


def _role_is(role: Role) -> Callable[[Matcher], bool]:
    return lambda m: m.role is role


# Each role a guard can name is a condition of its own: `responder`.
for word, role in ROLES.items():
    SITUATION(word)(_role_is(role))


def vocabulary() -> tuple[str, ...]:
    """Every condition an `on` guard can test, and `not`."""
    return tuple(sorted({*SITUATION.vocabulary(), "not"}))


@dataclass(frozen=True, slots=True)
class Holds:
    """A clause that is one condition, with its slots' words."""

    condition: Condition
    args: tuple[str, ...]

    def holds(self, m: Matcher) -> bool:
        return self.condition.test(m, *self.args)


@dataclass(frozen=True, slots=True)
class Not:
    """`not` and a clause."""

    inner: Test

    def holds(self, m: Matcher) -> bool:
        return not self.inner.holds(m)


@dataclass(frozen=True, slots=True)
class Broken:
    """A clause that is no condition. It raises its error when reached, so a
    guard that fails on an earlier clause stays silent, as it would unresolved."""

    error: SourceError

    def holds(self, m: Matcher) -> bool:
        raise self.error


type Test = Holds | Not | Broken


def compile_guard(guard: Guard) -> tuple[Test, ...]:
    """Each of a guard's clauses resolved to the condition it is."""
    return tuple(_compile(clause, guard.loc) for clause in guard.clauses)


def _compile(clause: str, loc: Loc | None) -> Test:
    words = clause.split()
    # Negation of any condition that binds nothing: `not partner-passed`. A
    # binding made under `not` would name something that does not exist, so the
    # inner condition may not bind.
    if words[:1] == ["not"] and len(words) > 1:
        if "as" in words:
            return Broken(
                SourceError(
                    loc,
                    f"`{clause}`: a negated condition cannot bind a name",
                    "bind it in a separate condition, outside the `not`",
                )
            )
        return Not(_compile(" ".join(words[1:]), loc))
    try:
        found = SITUATION.find(words, loc)
    except SourceError as e:
        return Broken(e)
    if found is None:
        return Broken(
            SourceError(
                loc,
                f"unknown situation condition {clause!r}",
                f"known conditions: {', '.join(vocabulary())}",
            )
        )
    condition, args = found
    return Holds(condition, tuple(args))
