"""Matching `on` guards against the auction state.

A guard is a comma-separated conjunction of clauses. Clauses are matched in
order and may bind a variable (`as M`), so a later clause can refer to an
earlier binding — `other-major as X` needs a major already bound. A guard's
specificity is its clause count.
"""

from __future__ import annotations

from dataclasses import dataclass

from .calls import Call, Kind
from .hands import SUITS
from .introspect import match_keywords
from .lines import Loc, SourceError
from .state import Force, Role, State

MAJORS = ("H", "S")
MINORS = ("C", "D")


# --- call classes ---------------------------------------------------------


def _is_class(call: Call, name: str) -> bool:
    """Does `call` belong to the named class of bids?"""
    if name == "any":
        return True
    if not call.is_bid:
        return False
    level, strain = call.level, call.strain
    match name:
        case "1-major":
            return level == 1 and strain in MAJORS
        case "1-minor":
            return level == 1 and strain in MINORS
        case "1-suit":
            return level == 1 and strain != "N"
        case "1NT" | "1N":
            return level == 1 and strain == "N"
        case "2NT" | "2N":
            return level == 2 and strain == "N"
        case "3NT" | "3N":
            return level == 3 and strain == "N"
        case "4NT" | "4N":
            return level == 4 and strain == "N"
        case "2C":
            return level == 2 and strain == "C"
        case "weak-two":
            return level == 2 and strain in ("D", "H", "S")
        case "preempt":
            return level >= 3 and strain != "N"
        case "major":
            return strain in MAJORS
        case "minor":
            return strain in MINORS
        case "suit":
            return strain != "N"
        case "notrump":
            return strain == "N"
    return False


CALL_CLASSES = frozenset(
    {
        "any",
        "1-major",
        "1-minor",
        "1-suit",
        "1NT",
        "1N",
        "2NT",
        "2N",
        "3NT",
        "3N",
        "4NT",
        "4N",
        "2C",
        "weak-two",
        "preempt",
        "major",
        "minor",
        "suit",
        "notrump",
    }
)


# --- guards --------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class Guard:
    """A parsed situation guard: a conjunction of clauses."""

    clauses: tuple[str, ...]
    loc: Loc | None = None

    @property
    def specificity(self) -> int:
        return len(self.clauses)

    def __str__(self) -> str:
        return ", ".join(self.clauses)


def parse_guard(text: str, loc: Loc | None = None) -> Guard:
    clauses = tuple(c.strip() for c in text.split(",") if c.strip())
    if not clauses:
        raise SourceError(loc, "`on` needs at least one condition")
    return Guard(clauses, loc)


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

    def match(self, guard: Guard) -> dict[str, str] | None:
        """Bindings if every clause holds, else None."""
        self.bindings = {}
        for clause in guard.clauses:
            if not self._clause(clause, guard.loc):
                return None
        return dict(self.bindings)

    # -- clauses --

    def _clause(self, clause: str, loc: Loc | None) -> bool:
        words = clause.split()
        match words:
            # roles
            case [role] if role in _ROLES:
                return self.role is _ROLES[role]
            case ["anyone"]:
                return True

            # Negation of any condition that binds nothing: `not partner-passed`.
            # A binding made under `not` would name something that does not
            # exist, so the inner condition may not bind.
            case ["not", *rest] if rest:
                if "as" in rest:
                    raise SourceError(
                        loc,
                        f"`{clause}`: a negated condition cannot bind a name",
                        "bind it in a separate condition, outside the `not`",
                    )
                return not self._clause(" ".join(rest), loc)

            # contest
            case ["uncontested"]:
                return not self.contested
            # The other side has made no *bid* — a double or redouble is
            # allowed. SAYC: bids keep their meaning over a double, so a
            # constructive structure written for an uncontested auction still
            # applies after one.
            case ["no-intervening-bid"]:
                other = 1 - self.st.side
                return not any(
                    c.is_bid for i, c in enumerate(self.st.auction.calls) if i % 2 == other
                )
            case ["contested"]:
                return self.contested

            # what partner's opening was, binding its suit
            case ["partner-opened", cls, "as", var]:
                return self._opened(cls, var, by_partner=True)
            case ["partner-opened", cls]:
                return self._opened(cls, None, by_partner=True)
            case ["we-opened", cls, "as", var]:
                return self._opened(cls, var, by_partner=False)
            case ["we-opened", cls]:
                return self._opened(cls, None, by_partner=False)
            # Whose contract is standing. `contested` cannot say this: it is true
            # for the rest of the auction once the opponents have bid anything,
            # including when they have since gone quiet and our side has bid over
            # them.
            case ["we-own-contract"]:
                return self.st.we_own_contract
            # The width of partner's shown range: narrow after a limit bid.
            case ["partner-range", spec]:
                return _cmp(self.st.partner_range, spec)
            # Neither doubled nor redoubled. A doubled contract is a different
            # decision — stand it, escape, or redouble — from one nobody has
            # challenged.
            # Passes since the last call that was not one. Two after a bid is the
            # pass-out seat: passing here ends the auction, which is what makes
            # balancing a different decision from passing with the auction live.
            case ["trailing-passes", spec]:
                n = 0
                for c in reversed(self.st.auction.calls):
                    if c.kind is not Kind.PASS:
                        break
                    n += 1
                return _cmp(n, spec)
            case ["undoubled"]:
                return self.st.auction.doubled_state() == 0
            # Partner made the standing bid: the contract on the table is
            # partner's, not ours or our side's in general.
            case ["partner-contract"]:
                sb = self.st.auction.last_bid()
                return sb is not None and sb[1] % 4 == self.st.partner_seat
            # This seat made the standing bid.
            case ["my-contract"]:
                sb = self.st.auction.last_bid()
                return sb is not None and sb[1] % 4 == self.st.seat
            # The strain of the standing bid.
            case ["contract-suit"]:
                sb = self.st.auction.last_bid()
                return sb is not None and sb[0].strain != "N"
            case ["contract-notrump"]:
                sb = self.st.auction.last_bid()
                return sb is not None and sb[0].strain == "N"
            # The strain of the standing bid, notrump included: what a new bid
            # has to outrank, and so whether it is the cheapest bid or a jump.
            case ["contract", "as", var]:
                sb = self.st.auction.last_bid()
                return sb is not None and self._bind(var, sb[0].strain)
            case ["they-own-contract"]:
                return self.st.auction.last_bid() is not None and not self.st.we_own_contract

            case ["they-opened"]:
                return self._they_opened("any", None)
            case ["they-opened", cls]:
                return self._they_opened(cls, None)
            case ["they-opened", cls, "as", var]:
                return self._they_opened(cls, var)

            # The suit an opponent has shown, and how they came in. Needed because
            # competing is a different system from responding: the same hand bids
            # differently over a takeout double than over a natural overcall.
            case ["they-doubled"]:
                # A double can only act on an opponent's bid, so "they
                # doubled" means the standing bid is *ours* and carries a
                # double. `we_own_contract` is what makes the double theirs.
                return self.st.auction.doubled_state() == 1 and self.st.we_own_contract
            case ["they-overcalled"]:
                return self._they_overcalled(None)

            # Explicit, because `they-overcalled as T` matches suits only: a
            # variable bound to "N" would be substituted into a constraint as a
            # metric by that name. A notrump overcall needs its own condition so
            # that some situation still describes what follows it.
            case ["they-overcalled-notrump"]:
                return self._they_overcalled_notrump()
            case ["they-overcalled", "as", var]:
                return self._they_overcalled(var)
            # The suit they are bidding now: the strain of their most recent bid,
            # which is the suit a double or a competitive bid is aimed at. When
            # they went back to an earlier suit (1S .. 2C .. 2D .. 2S) that is
            # spades, not the last new suit. After a notrump bid, the last suit
            # they showed.
            case ["their-suit", "as", var]:
                if not self.st.their_suits:
                    return False
                other = 1 - self.st.seat % 2
                last = next(
                    (
                        c
                        for i, c in reversed(list(enumerate(self.st.auction.calls)))
                        if i % 2 == other and c.is_bid
                    ),
                    None,
                )
                if last is not None and last.strain != "N":
                    return self._bind(var, last.strain)
                return self._bind(var, self.st.their_suits[-1])

            # partner's most recent bid
            case ["partner-bid", cls, "as", var]:
                return self._partner_bid(cls, var)
            case ["partner-bid", cls]:
                return self._partner_bid(cls, None)

            # our own previous bid
            case ["we-bid", cls, "as", var]:
                return self._our_bid(cls, var)
            case ["we-bid", cls]:
                return self._our_bid(cls, None)

            # Has this seat bid yet? Without this, "partner opened a minor" is
            # still true at responder's *second* turn, so one rule set would try
            # to apply where none of its calls is even legal any more.
            case ["our-first-call"]:
                return self.st.last_bid_by(self.st.seat) is None

            # How many calls this seat has made. A rebid structure belongs to a
            # specific turn: applying "opener's second call" at the third, where
            # the hand is already limited by the second, makes every rule
            # contradict what the seat has shown.
            case ["our-calls", spec]:
                return _cmp(self._our_call_count(), spec)

            # How many calls this seat has made since the opening bid. A dealer who
            # passed before anyone opened has called once but has not yet had a
            # chance to act over the opening, so `our-calls` cannot tell "coming
            # in over their opening" from "a later turn" for that seat. This can.
            case ["our-calls-since-opening", spec]:
                opening = next((i for i, c in enumerate(self.st.auction.calls) if c.is_bid), None)
                if opening is None:
                    return False
                n = sum(
                    1
                    for i in range(opening + 1, len(self.st.auction.calls))
                    if i % 4 == self.st.seat
                )
                return _cmp(n, spec)

            # How many calls this seat has made since partner first came in — a
            # bid or a double; for an advancer, the overcall or takeout double. An
            # advancer who passed before partner came in has called once but not
            # yet answered; `our-first-turn` cannot see the difference. Measured
            # from partner's first entry, not the latest, so the first answer is
            # not offered again each time partner bids on.
            case ["our-calls-since-partner-entered", spec]:
                entered = next(
                    (
                        i
                        for i, c in enumerate(self.st.auction.calls)
                        if (c.is_bid or c.kind is Kind.DOUBLE) and i % 4 == self.st.partner_seat
                    ),
                    None,
                )
                if entered is None:
                    return False
                n = sum(
                    1
                    for i in range(entered + 1, len(self.st.auction.calls))
                    if i % 4 == self.st.seat
                )
                return _cmp(n, spec)

            # How many calls partner has made. Needed to tell "partner rebid a
            # suit" from "partner's only bid was an artificial opening": 2C says
            # nothing about clubs, but `partner-bid suit as R` reads the call, not
            # what it promised, and would hand back C.
            case ["partner-calls", spec]:
                return _cmp(self._call_count(self.st.partner_seat), spec)

            # No call at all from this seat — not even a pass. A seat that has
            # already passed has limited its hand, so a response structure that
            # promises 8+ cannot apply there.
            case ["our-first-turn"]:
                return not any(i % 4 == self.st.seat for i in range(len(self.st.auction)))
            # This seat has made a call other than pass: bid, doubled or
            # redoubled. A seat that has only passed has declined its chance, and
            # in SAYC it stays out (balancing in the pass-out seat aside).
            case ["we-have-acted"]:
                return self._seat_acted()
            # The converse, for a seat that has had a turn: every call it has
            # made is a pass.
            case ["only-passed"]:
                has_called = any(i % 4 == self.st.seat for i in range(len(self.st.auction)))
                return has_called and not self._seat_acted()
            # Bids and doubles this seat has made since the other side first came
            # in (bid or doubled). For the opening side that is since the
            # overcall; for the defenders, since the opening. Zero means this
            # seat's first competitive decision is still to come.
            case ["competed", spec]:
                return _cmp(self.st.competed(self.st.seat), spec)
            # Partner has bid or doubled since this seat last did.
            case ["partner-acted-since-me"]:
                return self.st.partner_acted_since(self.st.seat)
            # Partner has made a bid since this seat last bid or doubled — new
            # information about partner's hand. A double repeats a judgement
            # rather than adding one.
            case ["partner-bid-since-me"]:
                return self.st.partner_bid_since(self.st.seat)
            # Partner has bid since this seat last called, a pass included: a bid
            # this seat has not yet answered.
            case ["partner-bid-since-my-call"]:
                return self.st.partner_bid_since_call(self.st.seat)
            # Partner's last bid ran from a double of our side's contract.
            case ["partner-ran"]:
                return self.st.ran_from_double(self.st.partner_seat)
            case ["we-have-bid"]:
                return self.st.last_bid_by(self.st.seat) is not None

            # A double is not a bid, so `partner-bid` never sees one — and a
            # negative double is forcing, which makes answering it mandatory.
            # Partner's last call was a pass: partner has said nothing since.
            case ["partner-redoubled"]:
                return self._last_call_by(self.st.partner_seat) == Kind.REDOUBLE
            # The standing contract has been doubled and redoubled.
            case ["doubled"]:
                return self.st.auction.doubled_state() == 1
            case ["redoubled"]:
                return self.st.auction.doubled_state() == 2
            case ["partner-passed"]:
                return self._last_call_by(self.st.partner_seat) == Kind.PASS
            case ["partner-doubled"]:
                return self._last_call_by(self.st.partner_seat) == Kind.DOUBLE
            # Our own last call was a double: what to do after it stands, is
            # redoubled, is run from, or is taken out by partner.
            case ["we-doubled"]:
                return self._last_call_by(self.st.seat) == Kind.DOUBLE

            # fit
            case ["fit", "as", var]:
                if self.st.agreed_trump is None:
                    return False
                return self._bind(var, self.st.agreed_trump)
            case ["fit"]:
                return self.st.has_fit
            case ["no-fit"]:
                return not self.st.has_fit

            # derived suits
            case ["other-major", "as", var]:
                return self._other(var, MAJORS)
            case ["other-minor", "as", var]:
                return self._other(var, MINORS)

            # obligations
            case ["forcing"]:
                return self.st.force in (Force.FORCING, Force.GAME_FORCING)
            case ["game-forcing"]:
                return self.st.force is Force.GAME_FORCING
            case ["invitational"]:
                return self.st.force is Force.INVITATIONAL
            case ["not-forcing"]:
                return self.st.force not in (Force.FORCING, Force.GAME_FORCING)
            case ["unforced"]:
                # No obligation of any kind. `not-forcing` is also true of an
                # invitation, so it cannot tell opener's simple raise from his
                # jump raise — and those call for different answers.
                return self.st.force is Force.NONE
            # The other side's obligations. A side whose last call forces, or
            # asks a question, has not chosen its contract: it will not play
            # where it is, so there is nothing yet to compete against or double.
            case ["they-forcing"]:
                return self._they_forcing()
            case ["they-not-forcing"]:
                return not self._they_forcing()
            # Their last bid asks partner a question (Stayman, a transfer), so its
            # strain is not a suit they hold. `as` binds that strain: the suit a
            # lead-directing double names.
            case ["they-asking"]:
                return self.st.askings[1 - self.st.seat % 2] is not None
            case ["they-asking", "as", var]:
                if self.st.askings[1 - self.st.seat % 2] is None:
                    return False
                other = 1 - self.st.seat % 2
                last = next(
                    (
                        c
                        for i, c in reversed(list(enumerate(self.st.auction.calls)))
                        if i % 2 == other and c.is_bid
                    ),
                    None,
                )
                return last is not None and last.strain != "N" and self._bind(var, last.strain)
            case ["asking", name]:
                return self.st.asking == name
            case ["asking"]:
                return self.st.asking is not None

            # misc
            case ["flag", name]:
                return name in self.st.flags
            case ["level", spec]:
                return _cmp(self.st.standing_level, spec)

            # Game is a different height in each strain — 3NT, four of a major,
            # five of a minor — so `level` cannot express it. This can: it is the
            # question "has the contract reached a game bonus?", which is what
            # decides whether there is anything left to invite.
            case ["at-game"]:
                sb = self.st.auction.last_bid()
                if sb is None:
                    return False
                level, strain = sb[0].level, sb[0].strain
                floor = {"N": 3, "H": 4, "S": 4, "C": 5, "D": 5}[strain]
                return level >= floor
            case ["below-game"]:
                sb = self.st.auction.last_bid()
                if sb is None:
                    return True
                level, strain = sb[0].level, sb[0].strain
                floor = {"N": 3, "H": 4, "S": 4, "C": 5, "D": 5}[strain]
                return level < floor
            case ["depth", spec]:
                return _cmp(self.st.depth, spec)
            case _:
                raise SourceError(
                    loc,
                    f"unknown situation condition {clause!r}",
                    f"known conditions: {', '.join(vocabulary())}",
                )

    # -- helpers --

    def _bind(self, var: str, value: str) -> bool:
        existing = self.bindings.get(var)
        if existing is not None and existing != value:
            return False
        self.bindings[var] = value
        return True

    def _opened(self, cls: str, var: str | None, *, by_partner: bool) -> bool:
        self._check_class(cls)
        seat = self.st.opening_seat()
        if seat is None:
            return False
        want = self.st.partner_seat if by_partner else self.st.seat
        if seat != want:
            return False
        call = self.st.opening_call()
        if call is None or not _is_class(call, cls):
            return False
        return self._bind(var, call.strain) if var else True

    def _partner_bid(self, cls: str, var: str | None) -> bool:
        self._check_class(cls)
        call = self.st.last_bid_by(self.st.partner_seat)
        if call is None or not _is_class(call, cls):
            return False
        return self._bind(var, call.strain) if var else True

    def _our_bid(self, cls: str, var: str | None) -> bool:
        self._check_class(cls)
        call = self.st.last_bid_by(self.st.seat)
        if call is None or not _is_class(call, cls):
            return False
        return self._bind(var, call.strain) if var else True

    def _they_opened(self, cls: str, var: str | None) -> bool:
        self._check_class(cls)
        seat = self.st.opening_seat()
        if seat is None or seat % 2 == self.st.seat % 2:
            return False
        call = self.st.opening_call()
        if call is None or not _is_class(call, cls):
            return False
        return self._bind(var, call.strain) if var else True

    def _they_overcalled(self, var: str | None) -> bool:
        """An opponent bid a *suit* after our side opened.

        Suit only: a notrump overcall is a different situation, and a variable
        bound to "N" would be substituted into a constraint as a metric named N.
        """
        opener = self.st.opening_seat()
        if opener is None or opener % 2 != self.st.seat % 2:
            return False
        for i in range(len(self.st.auction.calls) - 1, -1, -1):
            call = self.st.auction.calls[i]
            if i % 2 != self.st.seat % 2 and call.is_bid:
                if call.strain == "N":
                    return False
                return self._bind(var, call.strain) if var else True
        return False

    def _they_overcalled_notrump(self) -> bool:
        """An opponent bid notrump after our side opened."""
        opener = self.st.opening_seat()
        if opener is None or opener % 2 != self.st.seat % 2:
            return False
        for i in range(len(self.st.auction.calls) - 1, -1, -1):
            call = self.st.auction.calls[i]
            if i % 2 != self.st.seat % 2 and call.is_bid:
                return call.strain == "N"
        return False

    def _other(self, var: str, pair: tuple[str, str]) -> bool:
        """Bind `var` to the one of `pair` not already bound."""
        taken = {v for v in self.bindings.values() if v in pair}
        if len(taken) != 1:
            return False
        other = next(s for s in pair if s not in taken)
        return self._bind(var, other)

    def _our_call_count(self) -> int:
        return self._call_count(self.st.seat)

    def _call_count(self, seat: int) -> int:
        """How many calls that seat has made, passes included."""
        return sum(1 for i in range(len(self.st.auction.calls)) if i % 4 == seat)

    def _seat_acted(self) -> bool:
        return any(
            c.kind is not Kind.PASS
            for i, c in enumerate(self.st.auction.calls)
            if i % 4 == self.st.seat
        )

    def _they_forcing(self) -> bool:
        other = 1 - self.st.seat % 2
        return (
            self.st.forces[other] in (Force.FORCING, Force.GAME_FORCING)
            or self.st.askings[other] is not None
        )

    def _last_call_by(self, seat: int):
        """The kind of that seat's most recent call, or None if it has not called."""
        for i in range(len(self.st.auction.calls) - 1, -1, -1):
            if i % 4 == seat:
                return self.st.auction.calls[i].kind
        return None

    @staticmethod
    def _check_class(cls: str) -> None:
        if cls not in CALL_CLASSES:
            raise SourceError(
                None,
                f"unknown call class {cls!r}",
                f"one of: {', '.join(sorted(CALL_CLASSES))}",
            )


def vocabulary() -> tuple[str, ...]:
    """Every condition keyword `_clause` matches, read off its own patterns.

    The roles arm is `case [role] if role in _ROLES`, a capture rather than a
    literal, so it contributes `_ROLES` here instead of being read off.
    """
    return tuple(sorted(set(match_keywords(__file__, "_clause")) | set(_ROLES)))


_ROLES = {
    "dealer": Role.DEALER,
    "opener": Role.OPENER,
    "responder": Role.RESPONDER,
    "overcaller": Role.OVERCALLER,
    "advancer": Role.ADVANCER,
}


def _cmp(value: int, spec: str) -> bool:
    spec = spec.strip()
    for op in ("<=", ">=", "==", "<", ">"):
        if spec.startswith(op):
            n = int(spec[len(op) :])
            return {
                "<=": value <= n,
                ">=": value >= n,
                "==": value == n,
                "<": value < n,
                ">": value > n,
            }[op]
    return value == int(spec)


def suits_except(*taken: str) -> tuple[str, ...]:
    return tuple(s for s in SUITS if s not in taken)
