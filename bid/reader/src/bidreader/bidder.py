"""A bidding system (`System`): the call it makes for a hand after an
auction, the same as the Lean function `Bid.System.bidAfter`
(`Bid/Core/Rule.lean`) and so as `bidc bid`, and each call it makes there
with what it means (the children of the auction's node in `bidc build`'s tree). Each
system `bidc emit` compiles is a subclass holding its decision table
(`Bid/Lower/Table.lean`).

In: an auction as the `Call`s made so far, North dealing; a hand as thirteen
`Card`s. Out: the `Call` the system makes, or None where it has none (`bid`),
or as a `Choice` with what its rule says (`choose`); and the `CallOption`s
after an auction, each with its `When` (`calls`).

    sayc = Sayc()
    sayc.bid([parse_call("1H"), PASS], hand)   # Bid(1, Strain.SPADES)
    sayc.calls([parse_call("1H"), PASS])       # [CallOption(call=Bid(1, ...), ...), ...]
    sayc.has_calls([parse_call("1H"), PASS])   # True

It is the twin of `ts/bidder.ts`, part for part and with the same names. The
Lean definitions are the spec; each part here names the one it follows. A set
of hand classes is a `Mask`: an int whose bit `i` stands for the class at
index `i` of the universe (`HandClass.all`), which is built here in the same
order. Where `bidder.ts` walks a mask's classes one by one, this module mostly
works on whole masks: a metric's spread and a mask's bounds are read off the
masks of the classes with each value of the metric (`levels`), and `shown_in`
tries a class's placements as the placed counts they give. Pure Python: the
standard library and `bridgetypes` only.
"""

from __future__ import annotations

import importlib
import importlib.machinery
import importlib.util
import json
import sys
import weakref
from collections.abc import Callable, Iterable, Iterator, Sequence
from dataclasses import dataclass, field, replace
from pathlib import Path
from typing import Any, ClassVar, cast

from bridgetypes import calls
from bridgetypes.calls import Bid, Call, all_bids
from bridgetypes.cards import Card
from bridgetypes.ranks import Rank
from bridgetypes.when import When

from .choose import Choice, position

# --- sizes of the game -----------------------------------------------------------

#: Cards in a hand (`handSize`).
HAND_SIZE = 13
#: Cards of each rank in the deck (`perRank`).
PER_RANK = 4
#: High-card points of the ace, king, queen and jack.
ACE_HCP = 4
KING_HCP = 3
QUEEN_HCP = 2
JACK_HCP = 1
#: High-card points in the deck (`Strength.deckHcp`).
DECK_HCP = (ACE_HCP + KING_HCP + QUEEN_HCP + JACK_HCP) * PER_RANK
#: HCP of the queens and jacks in the deck (`qjHcp`).
QJ_HCP = (QUEEN_HCP + JACK_HCP) * PER_RANK
#: Spot cards in a suit, two to ten (`Strength.spots`).
SPOTS = 9
#: The most support points a class can have, plus one (`spValues`).
SP_VALUES = 53
#: The highest level a bid names (`maxLevel`).
MAX_LEVEL = 7
#: Strains at one level, clubs to notrump.
STRAINS = 5
SUIT_COUNT = 4
NOTRUMP = 4
#: Seats at the table.
SEATS = 4
#: Bits of a suit's holding (`Held`): ace, king, queen.
HELD_ACE = 1
HELD_KING = 2
HELD_QUEEN = 4
HELD_AK = HELD_ACE | HELD_KING
HELD_TOP = HELD_ACE | HELD_KING | HELD_QUEEN

SUIT_LETTERS = ("C", "D", "H", "S")
STRAIN_LETTERS = ("C", "D", "H", "S", "N")
SEAT_LETTERS = ("N", "E", "S", "W")

#: A suit's length past which each card is a length point (`totalPoints`).
LENGTH_POINTS_FROM = 4
#: Trumps from which dummy counts its short suits at the higher scale.
LONG_TRUMPS = 4
#: Trumps at or below which dummy counts no short-suit points.
SHORT_TRUMPS = 2
#: Dummy's points for a void, a singleton and a doubleton, with long trumps
#: and with three.
SHORTNESS_LONG = (5, 3, 1)
SHORTNESS_THREE = (3, 2, 1)
#: The shortest length a natural suit bid shows (`showsSuitOf`).
NATURAL_LENGTH = 4

# --- calls -----------------------------------------------------------------------

#: A call as a number: a bid is its rank, 1C 0 to 7N 34 (`Bid.rank`); then
#: pass, double and redouble.
type Code = int
BIDS = MAX_LEVEL * STRAINS
PASS: Code = BIDS
DOUBLE: Code = BIDS + 1
REDOUBLE: Code = BIDS + 2

#: The `Call` of each code.
CALLS: tuple[Call, ...] = (*all_bids(), calls.PASS, calls.DOUBLE, calls.REDOUBLE)


#: The code of each call that is not a bid.
OTHER_CODES: dict[Call, Code] = {calls.PASS: PASS, calls.DOUBLE: DOUBLE, calls.REDOUBLE: REDOUBLE}


def code_of(call: Call) -> Code:
    """The code of a `Call`."""
    return call.rank if isinstance(call, Bid) else OTHER_CODES[call]


def is_bid(c: Code) -> bool:
    return c < BIDS


def level_of(b: Code) -> int:
    return b // STRAINS + 1


def strain_of(b: Code) -> int:
    return b % STRAINS


def bid_of(level: int, strain: int) -> Code:
    return (level - 1) * STRAINS + strain


def acts(c: Code) -> bool:
    """Anything but a pass (`Call.acts`)."""
    return c != PASS


def enters(c: Code) -> bool:
    """A bid or a double (`State.enters`)."""
    return c not in (PASS, REDOUBLE)


#: The lowest level that scores a game in notrump, a major and a minor
#: (`Strain.gameLevel`).
NOTRUMP_GAME = 3
MAJOR_GAME = 4
MINOR_GAME = 5
#: The lowest suit that is a major: hearts.
LOWEST_MAJOR = 2


def game_level(strain: int) -> int:
    """The lowest level that scores a game (`Strain.gameLevel`)."""
    if strain == NOTRUMP:
        return NOTRUMP_GAME
    return MAJOR_GAME if strain >= LOWEST_MAJOR else MINOR_GAME


def reaches_game(c: Code) -> bool:
    return is_bid(c) and level_of(c) >= game_level(strain_of(c))


def at_game_level(c: Code) -> bool:
    return is_bid(c) and level_of(c) == game_level(strain_of(c))


# --- seats -----------------------------------------------------------------------

#: North 0, East 1, South 2, West 3; sides North-South 0, East-West 1.
type Seat = int
type Side = int
NORTH: Seat = 0


def lho(s: Seat) -> Seat:
    return (s + 1) % SEATS


def partner_of(s: Seat) -> Seat:
    return (s + 2) % SEATS


def rho(s: Seat) -> Seat:
    return (s + 3) % SEATS


def side_of(s: Seat) -> Side:
    return s % 2


# --- the universe of hand classes (`Bid/Hands/Universe.lean`) --------------------

#: Values each of a hand's ace and king counts can take.
COUNTS = PER_RANK + 1


@dataclass(frozen=True, slots=True)
class Strength:
    """A hand's honours: HCP, aces and kings (`Strength`)."""

    hcp: int
    aces: int
    kings: int

    @property
    def index(self) -> int:
        """Its place in index order: by HCP, then aces, then kings. The index of
        a sum of strengths is the sum of their indices, as no hand holds more
        than four aces or four kings."""
        return (self.hcp * COUNTS + self.aces) * COUNTS + self.kings


def strength_of_index(i: int) -> Strength:
    return Strength(i // (COUNTS * COUNTS), i // COUNTS % COUNTS, i % COUNTS)


@dataclass(frozen=True, slots=True)
class Honour:
    """What one honour is: its HCP, whether an ace or a king, and its bit in a
    holding (the jack has none)."""

    hcp: int
    ace: int
    king: int
    held: int


HONOURS = (
    Honour(ACE_HCP, 1, 0, HELD_ACE),
    Honour(KING_HCP, 0, 1, HELD_KING),
    Honour(QUEEN_HCP, 0, 0, HELD_QUEEN),
    Honour(JACK_HCP, 0, 0, 0),
)


@dataclass(frozen=True, slots=True)
class SuitOption:
    """One way the honours of a suit can fall: what they come to and which of
    the ace, king and queen they are (`suitOptions`)."""

    strength: Strength
    held: int


def suit_options(n: int) -> tuple[SuitOption, ...]:
    """The ways the honours of a suit of `n` cards can fall, without repeats."""
    out: list[SuitOption] = []
    seen: set[SuitOption] = set()
    for chosen in range(1 << len(HONOURS)):
        picked = [h for j, h in enumerate(HONOURS) if chosen & (1 << j)]
        if len(picked) > n or n - len(picked) > SPOTS:
            continue
        o = SuitOption(
            Strength(
                sum(h.hcp for h in picked), sum(h.ace for h in picked), sum(h.king for h in picked)
            ),
            sum(h.held for h in picked),
        )
        if o in seen:
            continue
        seen.add(o)
        out.append(o)
    return tuple(out)


SUIT_OPTIONS = tuple(suit_options(n) for n in range(HAND_SIZE + 1))

#: A shape: the length of each suit, clubs first.
type Shape = tuple[int, int, int, int]


@dataclass(frozen=True, slots=True)
class Universe:
    """The universe: each class's shape, HCP, aces and kings, at its index."""

    size: int
    #: Each suit's length in each class, clubs first.
    length: tuple[bytes, bytes, bytes, bytes]
    hcp: bytes
    aces: bytes
    kings: bytes
    #: The shapes, in order, and the index of each class's shape among them.
    shapes: tuple[Shape, ...]
    shape_of: tuple[int, ...]
    #: The index of each class, by `class_key`.
    index: dict[int, int]


def class_key(c: int, d: int, h: int, hcp: int, aces: int, kings: int) -> int:
    """A number naming a class by its shape and strength."""
    return (
        (((c * (HAND_SIZE + 1) + d) * (HAND_SIZE + 1) + h) * (DECK_HCP + 1) + hcp) * COUNTS + aces
    ) * COUNTS + kings


def strengths_of(shape: Shape) -> list[int]:
    """The strength indices a hand of `shape` can have, ascending."""
    acc = {0}
    for n in shape:
        acc = {i + o.strength.index for i in acc for o in SUIT_OPTIONS[n]}
    return sorted(acc)


def build_universe() -> Universe:
    """Every hand class in `HandClass.all` order: by shape (clubs, then
    diamonds, then hearts ascending), then by strength in index order."""
    shapes: list[Shape] = [
        (c, d, h, HAND_SIZE - c - d - h)
        for c in range(HAND_SIZE + 1)
        for d in range(HAND_SIZE + 1 - c)
        for h in range(HAND_SIZE + 1 - c - d)
    ]
    # The strengths a shape allows depend only on its lengths, in any order.
    by_lengths: dict[tuple[int, ...], list[int]] = {}
    length: list[list[int]] = [[] for _ in range(SUIT_COUNT)]
    hcp: list[int] = []
    aces: list[int] = []
    kings: list[int] = []
    shape_of: list[int] = []
    index: dict[int, int] = {}
    for k, shape in enumerate(shapes):
        key = tuple(sorted(shape))
        if key not in by_lengths:
            by_lengths[key] = strengths_of(shape)
        for si in by_lengths[key]:
            s = strength_of_index(si)
            index[class_key(shape[0], shape[1], shape[2], s.hcp, s.aces, s.kings)] = len(hcp)
            for t in range(SUIT_COUNT):
                length[t].append(shape[t])
            hcp.append(s.hcp)
            aces.append(s.aces)
            kings.append(s.kings)
            shape_of.append(k)
    return Universe(
        size=len(hcp),
        length=(bytes(length[0]), bytes(length[1]), bytes(length[2]), bytes(length[3])),
        hcp=bytes(hcp),
        aces=bytes(aces),
        kings=bytes(kings),
        shapes=tuple(shapes),
        shape_of=tuple(shape_of),
        index=index,
    )


#: How many classes Lean's universe holds (`HandClass.all_size`).
LEAN_CLASSES = 93692

U = build_universe()
N_CLASSES = U.size
if N_CLASSES != LEAN_CLASSES:
    raise RuntimeError(f"the universe has {N_CLASSES} classes, not {LEAN_CLASSES}")

# --- metrics (`Bid/Hands/Class.lean`, `Metric.lean`) ------------------------------

#: A metric as a number: hcp, total points, support points with each suit as
#: trump, the rule of 20, each suit's length, shortness, doubletons, aces,
#: kings, queens and jacks.
type Metric = int
M_HCP = 0
M_TOTAL = 1
M_SP = 2
M_R20 = 6
M_LENGTH = 7
M_SHORTNESS = 11
M_DOUBLETONS = 12
M_ACES = 13
M_KINGS = 14
M_QJ = 15
METRICS = 16

#: The metrics that are HCP plus something read off the shape alone.
HCP_PLUS = frozenset({M_HCP, M_TOTAL, M_R20, *range(M_SP, M_SP + SUIT_COUNT)})


def shortness(trumps: int, n: int) -> int:
    """What a short side suit is worth to a dummy with `trumps` trumps."""
    scale = SHORTNESS_LONG if trumps >= LONG_TRUMPS else SHORTNESS_THREE
    return scale[n] if n < len(scale) else 0


def shape_part(m: Metric, ls: Shape) -> int:
    """The part of metric `m` a class's shape gives: all of it for a length
    metric, what is added to the HCP for an HCP-plus one."""
    if m == M_HCP:
        return 0
    if m == M_TOTAL:
        return sum(max(0, n - LENGTH_POINTS_FROM) for n in ls)
    if M_SP <= m < M_SP + SUIT_COUNT:
        trumps = ls[m - M_SP]
        return 0 if trumps <= SHORT_TRUMPS else sum(shortness(trumps, n) for n in ls)
    if m == M_R20:
        a, b, *_ = sorted(ls, reverse=True)
        return a + b
    if M_LENGTH <= m < M_LENGTH + SUIT_COUNT:
        return ls[m - M_LENGTH]
    if m == M_SHORTNESS:
        return min(ls)
    if m == M_DOUBLETONS:
        return sum(1 for n in ls if n == 2)
    raise ValueError(f"metric {m} is not read off the shape")


def measure_all(m: Metric) -> bytes:
    """The metric `m` of every class, from its shape and strength."""
    if m == M_ACES:
        return U.aces
    if m == M_KINGS:
        return U.kings
    if m == M_QJ:
        return bytes(
            max(0, h - ACE_HCP * a - KING_HCP * k)
            for h, a, k in zip(U.hcp, U.aces, U.kings, strict=True)
        )
    by_shape = [shape_part(m, ls) for ls in U.shapes]
    if m in HCP_PLUS:
        return bytes(h + by_shape[s] for h, s in zip(U.hcp, U.shape_of, strict=True))
    return bytes(by_shape[s] for s in U.shape_of)


_columns: list[bytes | None] = [None] * METRICS


def column(m: Metric) -> bytes:
    """The value of metric `m` for every class, built the first time it is read."""
    col = _columns[m]
    if col is None:
        col = _columns[m] = measure_all(m)
    return col


def parse_suit(j: Any) -> int:
    if j not in SUIT_LETTERS:
        raise ValueError(f"not a suit: {json.dumps(j)}")
    return SUIT_LETTERS.index(j)


def parse_strain(j: Any) -> int:
    if j not in STRAIN_LETTERS:
        raise ValueError(f"not a strain: {json.dumps(j)}")
    return STRAIN_LETTERS.index(j)


SIMPLE_METRICS: dict[str, Metric] = {
    "hcp": M_HCP,
    "totalPoints": M_TOTAL,
    "ruleOf20": M_R20,
    "shortness": M_SHORTNESS,
    "doubletons": M_DOUBLETONS,
    "aces": M_ACES,
    "kings": M_KINGS,
    "queensJacks": M_QJ,
}


def parse_metric(j: Any) -> Metric:
    if isinstance(j, str) and j in SIMPLE_METRICS:
        return SIMPLE_METRICS[j]
    if isinstance(j, list) and j[0] == "supportPoints":
        return M_SP + parse_suit(j[1])
    if isinstance(j, list) and j[0] == "length":
        return M_LENGTH + parse_suit(j[1])
    raise ValueError(f"not a metric: {json.dumps(j)}")


# --- masks (`Bid/Hands/Mask.lean`) ------------------------------------------------

#: A set of hand classes: bit `i` for class `i`.
type Mask = int
EMPTY: Mask = 0
FULL: Mask = (1 << N_CLASSES) - 1
#: Bytes that `mask_of_flags` reads as members and as others.
IN = ord("1")
OUT = ord("0")


def mask_of_flags(flags: bytes) -> Mask:
    """The mask whose class `i` is a member where `flags[i]` is `IN`, each
    other byte `OUT`."""
    return int(flags[::-1], 2)


def flags_of(m: Mask) -> bytes:
    """Byte `i` is `IN` where class `i` is in `m`, else `OUT`."""
    return format(m, "b").zfill(N_CLASSES)[::-1].encode()


def mask_of_members(indices: Sequence[int]) -> Mask:
    """The mask of the classes at `indices`."""
    if not indices:
        return EMPTY
    flags = bytearray(bytes([OUT]) * N_CLASSES)
    for i in indices:
        flags[i] = IN
    return mask_of_flags(bytes(flags))


def members(m: Mask) -> Iterator[int]:
    """Each class in `m`, in order."""
    bits = format(m, "b")[::-1]
    i = bits.find("1")
    while i >= 0:
        yield i
        i = bits.find("1", i + 1)


_levels: list[tuple[Mask, ...] | None] = [None] * METRICS


def levels(m: Metric) -> tuple[Mask, ...]:
    """For each value of metric `m`, from zero to its greatest, the classes
    with that value; built the first time it is read."""
    got = _levels[m]
    if got is None:
        col = column(m)
        got = tuple(
            mask_of_flags(col.translate(bytes(IN if x == v else OUT for x in range(256))))
            for v in range(max(col) + 1)
        )
        _levels[m] = got
    return got


def lowest(lv: Sequence[Mask], m: Mask) -> int | None:
    """The least value whose classes meet `m`; None for none."""
    return next((v for v, x in enumerate(lv) if x & m), None)


def spread(m: Mask, metric: Metric) -> tuple[int, int] | None:
    """The least and greatest value of a metric over the classes in a mask;
    None for an empty mask (`Mask.spread`)."""
    lv = levels(metric)
    lo = lowest(lv, m)
    if lo is None:
        return None
    hi = next(v for v in range(len(lv) - 1, -1, -1) if lv[v] & m)
    return (lo, hi)


def spread_floor(m: Mask, metric: Metric) -> int:
    """The least value of a metric over a mask; zero for an empty one."""
    s = spread(m, metric)
    return 0 if s is None else s[0]


# --- constraints (`Bid/Hands/Constraint.lean`) ------------------------------------


@dataclass(frozen=True, slots=True)
class Range:
    """A closed interval with optional ends."""

    min: int | None
    max: int | None


def contains(r: Range, v: int) -> bool:
    return (r.min is None or r.min <= v) and (r.max is None or v <= r.max)


@dataclass(frozen=True, slots=True)
class Bound:
    metric: Metric
    range: Range


@dataclass(frozen=True, slots=True)
class Longer:
    longer: int
    shorter: int
    or_equal: bool


#: A metric of where a hand's honours are: the ace, king and queen of a suit
#: (`top`), its ace and king (`ak`), or the aces and kings outside the trump
#: suit (`sideAk`).
PLACED_KINDS = ("top", "ak", "sideAk")


@dataclass(frozen=True, slots=True)
class Placed:
    kind: str
    suit: int
    #: Its place among the placed metrics: by kind, then suit.
    slot: int

    @classmethod
    def of(cls, kind: str, suit: int) -> Placed:
        return cls(kind, suit, PLACED_KINDS.index(kind) * SUIT_COUNT + suit)


@dataclass(frozen=True, slots=True)
class PlacedBound:
    placed: Placed
    range: Range


@dataclass(frozen=True, slots=True)
class Term:
    bounds: tuple[Bound, ...]
    longer: tuple[Longer, ...]
    placed: tuple[PlacedBound, ...]
    notes: tuple[str, ...]


@dataclass(frozen=True, slots=True, eq=False, weakref_slot=True)
class Constraint:
    """Hands that meet any of its terms. Told apart by identity, so the masks
    of each are kept while it lives."""

    terms: tuple[Term, ...]


ANY = Constraint((Term((), (), (), ()),))
NEVER = Constraint(())


def parse_range(j: Any) -> Range:
    return Range(j["min"], j["max"])


def parse_placed(p: Any) -> Placed:
    if p[0] not in PLACED_KINDS:
        raise ValueError(f"not a placed metric: {json.dumps(p)}")
    return Placed.of(p[0], parse_suit(p[1]))


def parse_term(j: Any) -> Term:
    return Term(
        bounds=tuple(
            Bound(parse_metric(b["metric"]), parse_range(b["range"])) for b in j["bounds"]
        ),
        longer=tuple(
            Longer(parse_suit(x["longer"]), parse_suit(x["shorter"]), x["orEqual"])
            for x in j["longer"]
        ),
        placed=tuple(PlacedBound(parse_placed(p), parse_range(r)) for p, r in j["placed"]),
        notes=tuple(j["notes"]),
    )


def parse_constraint(j: Any) -> Constraint:
    return Constraint(tuple(parse_term(t) for t in j))


def conjoin_terms(a: Term, b: Term) -> Term:
    return Term(a.bounds + b.bounds, a.longer + b.longer, a.placed + b.placed, a.notes + b.notes)


def conjoin(a: Constraint, b: Constraint) -> Constraint:
    return Constraint(tuple(conjoin_terms(x, y) for x in a.terms for y in b.terms))


def disjoin(a: Constraint, b: Constraint) -> Constraint:
    return Constraint(a.terms + b.terms)


def has_placed(k: Constraint) -> bool:
    return any(t.placed for t in k.terms)


#: A placement: what each suit holds of the ace, king and queen, clubs first.
type Placement = tuple[int, int, int, int]


def placed_count(p: Placed, at: Placement) -> int:
    """The count a placed metric reads off a placement (`Placed.count`)."""
    if p.kind == "top":
        return (at[p.suit] & HELD_TOP).bit_count()
    if p.kind == "ak":
        return (at[p.suit] & HELD_AK).bit_count()
    return sum((at[t] & HELD_AK).bit_count() for t in range(SUIT_COUNT) if t != p.suit)


def term_holds(t: Term, i: int) -> bool:
    """Does class `i` meet the term's bounds and suit comparisons (`Term.holds`)?"""
    for b in t.bounds:
        if not contains(b.range, column(b.metric)[i]):
            return False
    for x in t.longer:
        a = U.length[x.longer][i]
        b = U.length[x.shorter][i]
        if (a < b) if x.or_equal else (a <= b):
            return False
    return True


def term_holds_at(t: Term, i: int, p: Placement) -> bool:
    """Does class `i` with its honours at `p` meet the term (`Term.holdsAt`)?"""
    if not term_holds(t, i):
        return False
    return all(contains(pb.range, placed_count(pb.placed, p)) for pb in t.placed)


def holds_at(k: Constraint, i: int, p: Placement) -> bool:
    return any(term_holds_at(t, i, p) for t in k.terms)


_bound_masks: dict[Bound, Mask] = {}
_longer_masks: dict[Longer, Mask] = {}
_term_masks: dict[tuple[tuple[Bound, ...], tuple[Longer, ...]], Mask] = {}
_constraint_masks: weakref.WeakKeyDictionary[Constraint, Mask] = weakref.WeakKeyDictionary()
_default_masks: weakref.WeakKeyDictionary[Constraint, Mask] = weakref.WeakKeyDictionary()


def bound_mask(b: Bound) -> Mask:
    m = _bound_masks.get(b)
    if m is None:
        m = EMPTY
        for v, x in enumerate(levels(b.metric)):
            if contains(b.range, v):
                m |= x
        _bound_masks[b] = m
    return m


def longer_mask(x: Longer) -> Mask:
    m = _longer_masks.get(x)
    if m is None:
        a = U.length[x.longer]
        b = U.length[x.shorter]
        flags = bytes(
            IN if (p >= q if x.or_equal else p > q) else OUT for p, q in zip(a, b, strict=True)
        )
        m = _longer_masks[x] = mask_of_flags(flags)
    return m


def term_mask(t: Term) -> Mask:
    """The classes that meet a term's bounds and suit comparisons, leaving out
    its bounds on where honours are (`Term.fastMask`)."""
    key = (t.bounds, t.longer)
    m = _term_masks.get(key)
    if m is None:
        m = FULL
        for b in t.bounds:
            m &= bound_mask(b)
        for x in t.longer:
            m &= longer_mask(x)
        _term_masks[key] = m
    return m


def fast_mask(k: Constraint) -> Mask:
    """The classes some term of `k` holds for, leaving out bounds on where
    honours are (`Constraint.fastMask`)."""
    m = _constraint_masks.get(k)
    if m is None:
        m = EMPTY
        for t in k.terms:
            m |= term_mask(t)
        _constraint_masks[k] = m
    return m


def default_mask(k: Constraint) -> Mask:
    """The classes that meet `k` with their honours at the default placement,
    where every placed count is zero."""
    m = _default_masks.get(k)
    if m is None:
        m = EMPTY
        for t in k.terms:
            if all(contains(pb.range, 0) for pb in t.placed):
                m |= term_mask(t)
        _default_masks[k] = m
    return m


def placed_mask(k: Constraint) -> Mask:
    """The classes some term of `k` that bounds where honours are holds for."""
    m = EMPTY
    for t in k.terms:
        if t.placed:
            m |= term_mask(t)
    return m


# --- placements (`Bid/Hands/Placement.lean`) --------------------------------------

#: Bits of one suit's holding in a placement's code.
HELD_BITS = 3
HELD_MASK = (1 << HELD_BITS) - 1

#: For each shape, its placements by strength index, each as a code: four
#: holdings of three bits, clubs lowest. Ace and king are told apart by no
#: placed metric, so a suit with one of them holds the ace: the placements kept
#: are one for each set of counts the placed metrics read.
_placements_by_shape: dict[int, dict[int, list[int]]] = {}


def reduce_held(held: int) -> int:
    ak = (held & HELD_AK).bit_count()
    return (0 if ak == 0 else HELD_ACE if ak == 1 else HELD_AK) | (held & HELD_QUEEN)


def shape_placements(i: int) -> dict[int, list[int]]:
    key = U.shape_of[i]
    by_strength = _placements_by_shape.get(key)
    if by_strength is not None:
        return by_strength
    acc: dict[int, dict[int, None]] = {0: {0: None}}
    for suit, n in enumerate(U.shapes[key]):
        nxt: dict[int, dict[int, None]] = {}
        for si, codes in acc.items():
            for o in SUIT_OPTIONS[n]:
                got = nxt.setdefault(si + o.strength.index, {})
                bits = reduce_held(o.held) << (HELD_BITS * suit)
                for c in codes:
                    got[c | bits] = None
        acc = nxt
    by_strength = {si: list(codes) for si, codes in acc.items()}
    _placements_by_shape[key] = by_strength
    return by_strength


def placement_of_code(code: int) -> Placement:
    return (
        code & HELD_MASK,
        (code >> HELD_BITS) & HELD_MASK,
        (code >> (2 * HELD_BITS)) & HELD_MASK,
        (code >> (3 * HELD_BITS)) & HELD_MASK,
    )


_counts_of_code: dict[frozenset[int], dict[int, tuple[int, ...]]] = {}
_counts_by_class: dict[frozenset[int], dict[int, list[tuple[int, ...]]]] = {}


def counts_of_code(code: int, used: frozenset[int]) -> tuple[int, ...]:
    """The count each placed metric reads off the placement with code `code`,
    by slot, each slot not in `used` read as zero."""
    known = _counts_of_code.setdefault(used, {})
    got = known.get(code)
    if got is None:
        at = placement_of_code(code)
        got = known[code] = tuple(
            placed_count(Placed.of(k, t), at) if Placed.of(k, t).slot in used else 0
            for k in PLACED_KINDS
            for t in range(SUIT_COUNT)
        )
    return got


def placed_counts_of(i: int, used: frozenset[int]) -> list[tuple[int, ...]]:
    """A placement of class `i` for each set of placed counts its placements
    have (`placements`, less those no placed metric tells apart), as those
    counts by slot, each slot not in `used` read as zero; without repeats."""
    known = _counts_by_class.setdefault(used, {})
    got = known.get(i)
    if got is None:
        si = Strength(U.hcp[i], U.aces[i], U.kings[i]).index
        got = known[i] = list({counts_of_code(c, used) for c in shape_placements(i).get(si, [])})
    return got


# --- what a set of hands holds (`Bid/Hands/Bounds.lean`) --------------------------


@dataclass(frozen=True, slots=True)
class Spread:
    lo: int
    hi: int
    mid: int


@dataclass(frozen=True, slots=True)
class QjFloor:
    aces: int
    kings: int
    qj: int


@dataclass(frozen=True, slots=True)
class Bounds:
    hcp: Spread
    min_length: tuple[int, ...]
    sp: tuple[Spread, ...]
    qj_floors: tuple[QjFloor, ...]


NO_SPREAD = Spread(0, 0, 0)
DEFAULT_BOUNDS = Bounds(
    hcp=NO_SPREAD,
    min_length=(0,) * SUIT_COUNT,
    sp=(NO_SPREAD,) * SUIT_COUNT,
    qj_floors=(),
)


def spread_of_counts(counts: Sequence[int]) -> Spread | None:
    """The spread of values counted in `counts`; None when it counts none
    (`Spread.ofCounts`)."""
    lo = -1
    hi = -1
    total = 0
    for v, n in enumerate(counts):
        if n > 0:
            if lo < 0:
                lo = v
            hi = v
            total += n
    if lo < 0:
        return None
    seen = 0
    mid = len(counts) - 1
    for v, n in enumerate(counts):
        seen += n
        if 2 * seen >= total:
            mid = v
            break
    return Spread(lo, hi, mid)


def counts_in(m: Mask, metric: Metric, size: int) -> list[int]:
    """How many classes of `m` have each value of `metric` below `size`."""
    lv = levels(metric)
    return [(lv[v] & m).bit_count() if v < len(lv) else 0 for v in range(size)]


def bounds_of(m: Mask) -> Bounds | None:
    """The bounds of a mask; None for an empty one (`Mask.bounds`)."""
    hcp = spread_of_counts(counts_in(m, M_HCP, DECK_HCP + 1))
    if hcp is None:
        return None
    ace_lv = levels(M_ACES)
    king_lv = levels(M_KINGS)
    qj_lv = levels(M_QJ)
    floors: list[QjFloor] = []
    for a in range(min(COUNTS, len(ace_lv))):
        with_aces = m & ace_lv[a]
        if not with_aces:
            continue
        for k in range(min(COUNTS, len(king_lv))):
            v = lowest(qj_lv, with_aces & king_lv[k])
            if v is not None:
                floors.append(QjFloor(a, k, v))
    return Bounds(
        hcp=hcp,
        min_length=tuple(lowest(levels(M_LENGTH + t), m) or 0 for t in range(SUIT_COUNT)),
        sp=tuple(
            spread_of_counts(counts_in(m, M_SP + t, SP_VALUES)) or NO_SPREAD
            for t in range(SUIT_COUNT)
        ),
        qj_floors=tuple(floors),
    )


# --- partnership totals (`Bid/Hands/Team.lean`) -----------------------------------

#: Which value of a spread a total reads: `least`, `most` or `middle`.
type Reading = str


@dataclass(frozen=True, slots=True)
class TotalLength:
    suit: int


@dataclass(frozen=True, slots=True)
class TotalHcp:
    reading: Reading


@dataclass(frozen=True, slots=True)
class TotalSp:
    trump: int
    reading: Reading


@dataclass(frozen=True, slots=True)
class TotalAces:
    pass


@dataclass(frozen=True, slots=True)
class TotalKings:
    pass


type Total = TotalLength | TotalHcp | TotalSp | TotalAces | TotalKings


def read_spread(r: Reading, s: Spread) -> int:
    return s.lo if r == "least" else s.hi if r == "most" else s.mid


def shift(r: Range, d: int) -> Range:
    """Both ends moved by `d`; a floor at or below zero is no floor (`Range.shift`)."""
    return Range(
        None if r.min is None or r.min + d <= 0 else r.min + d,
        None if r.max is None else r.max + d,
    )


def plain_term(bounds: Iterable[Bound]) -> Term:
    return Term(tuple(bounds), (), (), ())


def less(metric: Metric, want: Range, known: int) -> Constraint:
    """`metric` within `want` once partner's `known` share is taken off
    (`Team.less`)."""
    r = shift(want, -known)
    if r.min is None and r.max is None:
        return ANY
    return Constraint((plain_term([Bound(metric, r)]),))


def open_range(lo: int, hi: int) -> Range:
    """A range of counts or HCP, its floor dropped at zero (`Team.openRange`)."""
    return Range(None if lo == 0 else lo, hi)


def runs(counts: Iterable[int]) -> list[Range]:
    """Consecutive counts as ranges, open at none and at all four (`Team.runs`)."""
    spans: list[list[int]] = []
    for n in counts:
        if spans and spans[-1][1] + 1 == n:
            spans[-1][1] = n
        else:
            spans.append([n, n])
    return [
        Range(lo, hi)
        if lo == hi
        else Range(None if lo == 0 else lo, None if hi == PER_RANK else hi)
        for lo, hi in spans
    ]


def verdict(
    p: Bounds, counts_aces: bool, want: Range, aces: int, kings: int, qj: int
) -> bool | None:
    """Does the partnership's count land in `want`, whichever holding partner
    can have; None when partner can hold nothing opposite it (`Team.verdict`)."""
    found = False
    every = True
    for f in p.qj_floors:
        if aces + f.aces <= PER_RANK and kings + f.kings <= PER_RANK and qj + f.qj <= QJ_HCP:
            found = True
            if not contains(want, aces + f.aces if counts_aces else kings + f.kings):
                every = False
    return every if found else None


def add_grouped(groups: list[tuple[Range | None, list[int]]], key: Range | None, n: int) -> None:
    """`n` added to the group of `key`, a new group at the end if none has it."""
    for rng, members in groups:
        if rng == key:
            members.append(n)
            return
    groups.append((key, [n]))


def team_count(p: Bounds, counts_aces: bool, want: Range) -> Constraint:
    """`team-aces` (`counts_aces`) or `team-kings` as a constraint on this hand
    (`Team.count`)."""
    which = M_ACES if counts_aces else M_KINGS
    other = M_KINGS if counts_aces else M_ACES

    def split(own: int, oth: int) -> tuple[int, int]:
        return (own, oth) if counts_aces else (oth, own)

    def hcp_of(own: int, oth: int, qj: int) -> int:
        a, k = split(own, oth)
        return ACE_HCP * a + KING_HCP * k + qj

    def exactly(m: Metric, n: int) -> Bound:
        return Bound(m, Range(n, n))

    counts = range(PER_RANK + 1)
    qjs = range(QJ_HCP + 1)
    pure: list[int] = []
    never: list[int] = []
    split_terms: list[Term] = []
    for own in counts:
        yes: list[tuple[int, int]] = []
        no: list[tuple[int, int]] = []
        for oth in counts:
            for qj in qjs:
                a, k = split(own, oth)
                v = verdict(p, counts_aces, want, a, k, qj)
                if v is True:
                    yes.append((oth, qj))
                elif v is False:
                    no.append((oth, qj))
        if not yes and not no:
            never.append(own)
        elif not no:
            pure.append(own)
        elif not yes:
            continue
        else:
            yh = [hcp_of(own, oth, qj) for oth, qj in yes]
            lo = min(yh)
            hi = max(yh)
            if not any(lo <= hcp_of(own, oth, qj) <= hi for oth, qj in no):
                split_terms.append(
                    plain_term([Bound(M_HCP, open_range(lo, hi)), exactly(which, own)])
                )
            else:
                by_hcp: list[tuple[Range | None, list[int]]] = []
                extra: list[Term] = []

                for oth in counts:
                    a, k = split(own, oth)
                    y = [
                        hcp_of(own, oth, qj)
                        for qj in qjs
                        if verdict(p, counts_aces, want, a, k, qj) is True
                    ]
                    n = [
                        hcp_of(own, oth, qj)
                        for qj in qjs
                        if verdict(p, counts_aces, want, a, k, qj) is False
                    ]
                    if not y:
                        continue
                    if not n:
                        add_grouped(by_hcp, None, oth)
                    else:
                        ylo = min(y)
                        yhi = max(y)
                        if not any(ylo <= h <= yhi for h in n):
                            add_grouped(by_hcp, open_range(ylo, yhi), oth)
                        else:
                            extra.extend(
                                plain_term(
                                    [
                                        Bound(M_HCP, Range(h, h)),
                                        exactly(which, own),
                                        exactly(other, oth),
                                    ]
                                )
                                for h in y
                            )
                grouped = [
                    plain_term([exactly(which, own), Bound(other, run)])
                    if rng is None
                    else plain_term([Bound(M_HCP, rng), exactly(which, own), Bound(other, run)])
                    for rng, others in by_hcp
                    for run in runs(others)
                ]
                split_terms.extend(extra)
                split_terms.extend(grouped)
    up = list(pure)
    for n in never:
        if n > 0 and n - 1 in up:
            up.append(n)
    for n in reversed(never):
        if n + 1 in up:
            up.append(n)
    ordered = [n for n in counts if n in up]
    terms = [plain_term([Bound(which, r)]) for r in runs(ordered)] + split_terms
    return NEVER if not terms else Constraint(tuple(terms))


def resolve_total(p: Bounds, want: Range, t: Total) -> Constraint:
    """A partnership total as a constraint on this hand, against partner's
    bounds (`Team.resolve`)."""
    match t:
        case TotalLength(suit):
            return less(M_LENGTH + suit, want, p.min_length[suit])
        case TotalHcp(reading):
            return less(M_HCP, want, read_spread(reading, p.hcp))
        case TotalSp(trump, reading):
            sp = p.sp[trump]
            s = p.hcp if p.hcp.hi - p.hcp.lo < sp.hi - sp.lo else sp
            return less(M_SP + trump, want, read_spread(reading, s))
        case TotalAces():
            return team_count(p, True, want)
        case TotalKings():
            return team_count(p, False, want)


# --- needs (`Needs`, `Needs.resolve`) ----------------------------------------------


@dataclass(frozen=True, slots=True)
class Plain:
    c: Constraint


@dataclass(frozen=True, slots=True)
class TotalNeeds:
    total: Total
    want: Range


@dataclass(frozen=True, slots=True, eq=False, weakref_slot=True)
class Join:
    """Both of two needs (`and`) or either (`or`)."""

    both: bool
    a: Needs
    b: Needs
    has_total: bool


type Needs = Plain | TotalNeeds | Join


def parse_total(j: Any) -> Total:
    if j == "aces":
        return TotalAces()
    if j == "kings":
        return TotalKings()
    if j[0] == "length":
        return TotalLength(parse_suit(j[1]))
    if j[0] == "hcp":
        return TotalHcp(j[1])
    if j[0] == "sp":
        return TotalSp(parse_suit(j[1]), j[2])
    raise ValueError(f"not a total: {json.dumps(j)}")


def needs_has_total(n: Needs) -> bool:
    return isinstance(n, TotalNeeds) or (isinstance(n, Join) and n.has_total)


def parse_needs(j: Any) -> Needs:
    match j[0]:
        case "plain":
            return Plain(parse_constraint(j[1]))
        case "total":
            return TotalNeeds(parse_total(j[1]), parse_range(j[2]))
        case "and" | "or":
            a = parse_needs(j[1])
            b = parse_needs(j[2])
            return Join(j[0] == "and", a, b, needs_has_total(a) or needs_has_total(b))
    raise ValueError(f"not needs: {json.dumps(j)}")


_resolved: weakref.WeakKeyDictionary[Join, Constraint] = weakref.WeakKeyDictionary()


def resolve_needs(n: Needs, partner: Callable[[], Bounds]) -> Constraint:
    """The constraint `n` is, each total resolved against partner's bounds,
    which are read only if `n` has a total. One with no total is resolved
    once."""
    match n:
        case Plain(c):
            return c
        case TotalNeeds(total, want):
            return resolve_total(partner(), want, total)
        case Join():
            known = _resolved.get(n)
            if known is not None:
                return known
            a = resolve_needs(n.a, partner)
            b = resolve_needs(n.b, partner)
            k = conjoin(a, b) if n.both else disjoin(a, b)
            if not n.has_total:
                _resolved[n] = k
            return k


#: A value for no agreed suit and for each suit: index 0 for none, 1 + suit.
type ByFit[T] = tuple[T, T, T, T, T]


def parse_by_fit[T](j: Any, read: Callable[[Any], T]) -> ByFit[T]:
    if "any" in j:
        v = read(j["any"])
        return (v, v, v, v, v)
    return (read(j["none"]), read(j["C"]), read(j["D"]), read(j["H"]), read(j["S"]))


def fit_index(fit: int | None) -> int:
    return 0 if fit is None else fit + 1


# --- the state of an auction (`Bid/Core/State.lean`, `Force.lean`) ---------------

#: `none`, `invitational`, `forcing`, `gameForcing`, `signoff` or `asking`.
type Force = str
#: `undoubled`, `doubled` or `redoubled`.
type Doubled = str


def carry(standing: Force, call: Code, stated: Force, asks: bool) -> Force:
    """The force a call leaves its own side under (`Force.carry`)."""
    yields = stated in ("none", "invitational", "forcing")
    f = (
        "gameForcing"
        if standing == "gameForcing" and not reaches_game(call) and not asks and yields
        else stated
    )
    if f == "gameForcing" and reaches_game(call):
        return "none"
    if f == "forcing" and not asks and reaches_game(call):
        return "none"
    if f == "invitational" and at_game_level(call):
        return "none"
    return f


@dataclass(frozen=True, slots=True)
class Effects:
    """What a call does besides being made (`Effects`)."""

    shows: Mask
    force: Force
    asking: str | None
    agree: int | None
    shows_suit: int | None
    sets: tuple[str, ...]
    tag: str


def plain_effects(shows: Mask) -> Effects:
    return Effects(shows, "none", None, None, None, (), "")


@dataclass(frozen=True, slots=True)
class TaggedBid:
    bid: Code
    tag: str


@dataclass(frozen=True, slots=True)
class SeatFacts:
    shown: Mask
    calls: int
    acted: bool
    last_call: Code | None
    last_bid: TaggedBid | None
    since_opening: int
    since_partner_entered: int | None
    competed: int
    partner_acted_since: bool
    partner_bid_since: bool
    partner_bid_since_call: bool
    ran_from_double: bool


@dataclass(frozen=True, slots=True)
class SideFacts:
    fit: int | None
    suits: tuple[int, ...]
    force: Force
    asking: str | None
    last_bid: Code | None
    first_actor: Seat | None


@dataclass(frozen=True, slots=True)
class Opening:
    seat: Seat
    bid: Code
    tag: str


@dataclass(frozen=True, slots=True)
class Standing:
    bid: Code
    seat: Seat


@dataclass(frozen=True, slots=True)
class Action:
    seat: Seat
    call: Code


@dataclass(frozen=True, slots=True, eq=False, weakref_slot=True)
class State:
    """Told apart by identity, so the hands it deals are kept while it lives."""

    seat: Seat
    seats: tuple[SeatFacts, ...]
    sides: tuple[SideFacts, ...]
    opening: Opening | None
    standing: Standing | None
    doubled: Doubled
    trailing_passes: int
    depth: int
    #: The last two calls that act, latest first.
    last_actions: tuple[Action, ...]
    flags: tuple[str, ...]
    leading_passes: int


#: Calls that act a state remembers (`State.lastActions`).
LAST_ACTIONS = 2
#: Passes in a row that end an auction with a bid in it, and that pass one out.
PASSES_TO_END = 3
PASSES_OUT = 4

START_SEAT = SeatFacts(
    shown=FULL,
    calls=0,
    acted=False,
    last_call=None,
    last_bid=None,
    since_opening=0,
    since_partner_entered=None,
    competed=0,
    partner_acted_since=False,
    partner_bid_since=False,
    partner_bid_since_call=False,
    ran_from_double=False,
)
START_SIDE = SideFacts(
    fit=None, suits=(), force="none", asking=None, last_bid=None, first_actor=None
)


def start(dealer: Seat) -> State:
    """The state before the first call, `dealer` to call (`State.start`)."""
    return State(
        seat=dealer,
        seats=(START_SEAT,) * SEATS,
        sides=(START_SIDE, START_SIDE),
        opening=None,
        standing=None,
        doubled="undoubled",
        trailing_passes=0,
        depth=0,
        last_actions=(),
        flags=(),
        leading_passes=0,
    )


def runs_from_double(s: State, seat: Seat) -> bool:
    """Was a bid by `seat` just now a run from a double (`State.runsFromDouble`)?"""
    if len(s.last_actions) < LAST_ACTIONS:
        return False
    d, b = s.last_actions
    return (
        d.call == DOUBLE
        and is_bid(b.call)
        and side_of(d.seat) != side_of(seat)
        and side_of(b.seat) == side_of(seat)
    )


def step(s: State, call: Code, e: Effects) -> State:
    """The state after the seat to call makes `call` with effects `e` (`State.step`)."""
    seat = s.seat
    side = side_of(seat)
    their_first = s.sides[1 - side].first_actor is not None
    f = s.seats[seat]
    caller = SeatFacts(
        shown=f.shown & e.shows,
        calls=f.calls + 1,
        acted=f.acted or acts(call),
        last_call=call,
        last_bid=TaggedBid(call, e.tag) if is_bid(call) else f.last_bid,
        since_opening=f.since_opening + 1 if s.opening is not None else f.since_opening,
        since_partner_entered=None
        if f.since_partner_entered is None
        else f.since_partner_entered + 1,
        competed=f.competed + 1 if their_first and acts(call) else f.competed,
        partner_acted_since=False if acts(call) else f.partner_acted_since,
        partner_bid_since=False if acts(call) else f.partner_bid_since,
        partner_bid_since_call=False,
        ran_from_double=runs_from_double(s, seat) if is_bid(call) else f.ran_from_double,
    )
    pf = s.seats[partner_of(seat)]
    partner = replace(
        pf,
        since_partner_entered=0
        if enters(call) and pf.since_partner_entered is None
        else pf.since_partner_entered,
        partner_acted_since=pf.partner_acted_since or (acts(call) and pf.acted),
        partner_bid_since=pf.partner_bid_since or (is_bid(call) and pf.acted),
        partner_bid_since_call=pf.partner_bid_since_call or (is_bid(call) and pf.calls > 0),
    )
    seats = list(s.seats)
    seats[seat] = caller
    seats[partner_of(seat)] = partner
    own = s.sides[side]
    own_next = SideFacts(
        fit=e.agree if e.agree is not None else own.fit,
        suits=(*own.suits, e.shows_suit)
        if e.shows_suit is not None and e.shows_suit not in own.suits
        else own.suits,
        force=carry(own.force, call, e.force, e.asking is not None),
        asking=e.asking,
        last_bid=call if is_bid(call) else own.last_bid,
        first_actor=seat if own.first_actor is None and acts(call) else own.first_actor,
    )
    them = s.sides[1 - side]
    them_next = (
        replace(them, force="gameForcing" if them.force == "gameForcing" else "none", asking=None)
        if is_bid(call)
        else them
    )
    sides = [own_next, them_next] if side == 0 else [them_next, own_next]
    flags = list(s.flags)
    for x in e.sets:
        if x not in flags:
            flags.append(x)
    if is_bid(call):
        doubled = "undoubled"
    elif call == DOUBLE:
        doubled = "doubled"
    elif call == REDOUBLE:
        doubled = "redoubled"
    else:
        doubled = s.doubled
    return State(
        seat=lho(seat),
        seats=tuple(seats),
        sides=tuple(sides),
        opening=Opening(seat, call, e.tag) if s.opening is None and is_bid(call) else s.opening,
        standing=Standing(call, seat) if is_bid(call) else s.standing,
        doubled=doubled,
        trailing_passes=0 if acts(call) else s.trailing_passes + 1,
        depth=s.depth + 1,
        last_actions=(Action(seat, call), *s.last_actions)[:LAST_ACTIONS]
        if acts(call)
        else s.last_actions,
        flags=tuple(flags),
        leading_passes=s.leading_passes,
    )


def finished(s: State) -> bool:
    """The auction is over (`State.finished`)."""
    return (
        (s.trailing_passes >= PASSES_TO_END and s.standing is not None)
        or (s.depth == PASSES_OUT and s.trailing_passes == PASSES_OUT)
        or s.leading_passes >= PASSES_OUT
    )


def legal(s: State, c: Code) -> bool:
    if finished(s):
        return False
    if c == PASS:
        return True
    if is_bid(c):
        return s.standing is None or c > s.standing.bid
    if s.standing is None:
        return False
    if c == DOUBLE:
        return side_of(s.standing.seat) != side_of(s.seat) and s.doubled == "undoubled"
    return side_of(s.standing.seat) == side_of(s.seat) and s.doubled == "doubled"


_dealables: weakref.WeakKeyDictionary[State, Mask] = weakref.WeakKeyDictionary()


def dealable(s: State) -> Mask:
    """The hands the seat to call can be dealt (`State.dealable`): what it has
    shown, within the HCP, aces and kings the other three seats leave. Kept for
    each state."""
    m = _dealables.get(s)
    if m is None:
        m = _dealables[s] = dealable_of(s)
    return m


def dealable_of(s: State) -> Mask:
    others = (lho(s.seat), partner_of(s.seat), rho(s.seat))

    def floor(m: Metric) -> int:
        return sum(spread_floor(s.seats[o].shown, m) for o in others)

    hcp = max(0, DECK_HCP - floor(M_HCP))
    aces = max(0, PER_RANK - floor(M_ACES))
    kings = max(0, PER_RANK - floor(M_KINGS))
    ceiling = term_mask(
        plain_term(
            [
                Bound(M_HCP, Range(None, hcp)),
                Bound(M_ACES, Range(None, aces)),
                Bound(M_KINGS, Range(None, kings)),
            ]
        )
    )
    return s.seats[s.seat].shown & ceiling


def partner_mask(s: State) -> Mask:
    """The hands partner of the seat to call can hold (`State.partnerMask`)."""
    others = (s.seat, lho(s.seat), rho(s.seat))
    floor = sum(spread_floor(s.seats[o].shown, M_HCP) for o in others)
    ceiling = bound_mask(Bound(M_HCP, Range(None, DECK_HCP - floor)))
    shown = s.seats[partner_of(s.seat)].shown
    capped = shown & ceiling
    return shown if capped == EMPTY else capped


def partner_bounds(s: State) -> Bounds:
    b = bounds_of(partner_mask(s))
    return DEFAULT_BOUNDS if b is None else b


# --- guards (`Bid/Core/Guard.lean`) -----------------------------------------------

type ValueData = int | bool | str | tuple[int, ...] | tuple[str, ...]


@dataclass(frozen=True, slots=True)
class Value:
    """A value a guard reads: its type (`nat`, `bool`, `seat`, `bid`,
    `strain`, `call`, `force`, `name`, `strains`, `names`, `doubled`), what it
    is, and a bid's tag. Two are equal when all three are (`Value` equality)."""

    t: str
    v: ValueData
    tag: str = ""


def number(v: Value) -> int:
    """What a count, seat, strain, bid or call value is, as a number."""
    if not isinstance(v.v, int):
        raise TypeError(f"not a number: {v}")
    return v.v


def parse_bid(j: Any) -> Code:
    level = j["level"]
    if not 1 <= level <= MAX_LEVEL:
        raise ValueError(f"not a bid: {json.dumps(j)}")
    return bid_of(level, parse_strain(j["strain"]))


def parse_call_json(j: Any) -> Code:
    if j == "P":
        return PASS
    if j == "X":
        return DOUBLE
    if j == "XX":
        return REDOUBLE
    return parse_bid(j)


def parse_seat(j: Any) -> Seat:
    if j not in SEAT_LETTERS:
        raise ValueError(f"not a seat: {json.dumps(j)}")
    return SEAT_LETTERS.index(j)


def parse_value(j: Any) -> Value:
    match j[0]:
        case "nat" | "bool" | "force" | "name" | "doubled":
            return Value(j[0], j[1])
        case "seat":
            return Value("seat", parse_seat(j[1]))
        case "bid":
            return Value("bid", parse_bid(j[1]), j[2])
        case "strain":
            return Value("strain", parse_strain(j[1]))
        case "call":
            return Value("call", parse_call_json(j[1]))
        case "strains":
            return Value("strains", tuple(parse_strain(x) for x in j[1]))
        case "names":
            return Value("names", tuple(j[1]))
    raise ValueError(f"not a value: {json.dumps(j)}")


#: Each seat a guard names, from the seat to call.
WHO: dict[str, Callable[[Seat], Seat]] = {
    "me": lambda s: s,
    "partner": partner_of,
    "lho": lho,
    "rho": rho,
}


def team_at(s: Seat, t: str) -> Side:
    """`us` is the side of the seat to call."""
    return side_of(s) if t == "us" else 1 - side_of(s)


def range_of(s: State, seat: Seat) -> int | None:
    """See `SeatField.range`: the width of the seat's shown HCP range, or with
    a suit agreed, the narrower of that and its support-point range."""
    shown = s.seats[seat].shown
    h = spread(shown, M_HCP)
    if h is None:
        return None
    width = h[1] - h[0]
    fit = s.sides[side_of(seat)].fit
    if fit is None:
        return width
    sp = spread(shown, M_SP + fit)
    if sp is None:
        return None
    return min(width, sp[1] - sp[0])


def nat_or_none(v: int | None) -> Value | None:
    return None if v is None else Value("nat", v)


#: How a guard reads each field of a seat, given the state and the seat.
SEAT_FIELDS: dict[str, Callable[[State, Seat], Value | None]] = {
    "calls": lambda s, x: Value("nat", s.seats[x].calls),
    "acted": lambda s, x: Value("bool", s.seats[x].acted),
    "lastCall": lambda s, x: None if (c := s.seats[x].last_call) is None else Value("call", c),
    "lastBid": lambda s, x: (
        None if (b := s.seats[x].last_bid) is None else Value("bid", b.bid, b.tag)
    ),
    "sinceOpening": lambda s, x: Value("nat", s.seats[x].since_opening),
    "sincePartnerEntered": lambda s, x: nat_or_none(s.seats[x].since_partner_entered),
    "competed": lambda s, x: Value("nat", s.seats[x].competed),
    "partnerActedSince": lambda s, x: Value("bool", s.seats[x].partner_acted_since),
    "partnerBidSince": lambda s, x: Value("bool", s.seats[x].partner_bid_since),
    "partnerBidSinceCall": lambda s, x: Value("bool", s.seats[x].partner_bid_since_call),
    "ranFromDouble": lambda s, x: Value("bool", s.seats[x].ran_from_double),
    "range": lambda s, x: nat_or_none(range_of(s, x)),
}

#: How a guard reads each field of a side, given the side's facts.
SIDE_FIELDS: dict[str, Callable[[SideFacts], Value | None]] = {
    "fit": lambda x: None if x.fit is None else Value("strain", x.fit),
    "suits": lambda x: Value("strains", x.suits),
    "force": lambda x: Value("force", x.force),
    "asking": lambda x: None if x.asking is None else Value("name", x.asking),
    "lastBid": lambda x: None if x.last_bid is None else Value("bid", x.last_bid),
    "firstActor": lambda x: None if x.first_actor is None else Value("seat", x.first_actor),
    "acted": lambda x: Value("bool", x.first_actor is not None),
}

#: An expression or guard, compiled to a function of the state.
type ExprFn = Callable[[State], Value | None]
type GuardFn = Callable[[State], bool]

#: How a guard reads each field of the whole auction.
STATE_FIELDS: dict[str, ExprFn] = {
    "openingSeat": lambda s: None if s.opening is None else Value("seat", s.opening.seat),
    "openingBid": lambda s: (
        None if s.opening is None else Value("bid", s.opening.bid, s.opening.tag)
    ),
    "standingSeat": lambda s: None if s.standing is None else Value("seat", s.standing.seat),
    "standingBid": lambda s: None if s.standing is None else Value("bid", s.standing.bid),
    "standingLevel": lambda s: Value("nat", 0 if s.standing is None else level_of(s.standing.bid)),
    "doubled": lambda s: Value("doubled", s.doubled),
    "trailingPasses": lambda s: Value("nat", s.trailing_passes),
    "depth": lambda s: Value("nat", s.depth),
    "flags": lambda s: Value("names", s.flags),
}


def compile_field(j: Any) -> ExprFn:
    if isinstance(j, list) and j[0] == "seat":
        who = WHO[j[1]]
        read_seat = SEAT_FIELDS[j[2]]
        return lambda s: read_seat(s, who(s.seat))
    if isinstance(j, list) and j[0] == "side":
        t = j[1]
        read_side = SIDE_FIELDS[j[2]]
        return lambda s: read_side(s.sides[team_at(s.seat, t)])
    if isinstance(j, str) and j in STATE_FIELDS:
        return STATE_FIELDS[j]
    raise ValueError(f"not a field: {json.dumps(j)}")


def read_part(p: str, v: Value) -> Value | None:
    """A part of a value (`Part.read`)."""
    if v.t == "bid":
        b = v.v
        assert isinstance(b, int)
        if p == "strain":
            return Value("strain", strain_of(b))
        if p == "level":
            return Value("nat", level_of(b))
        if p == "gameLevel":
            return Value("nat", game_level(strain_of(b)))
        if p == "tag":
            return Value("name", v.tag)
    if p == "count" and v.t in ("strains", "names"):
        assert isinstance(v.v, tuple)
        return Value("nat", len(v.v))
    if p == "last" and v.t == "strains":
        assert isinstance(v.v, tuple)
        return None if not v.v else Value("strain", v.v[-1])
    return None


def compile_expr(j: Any) -> ExprFn:
    match j[0]:
        case "field":
            return compile_field(j[1])
        case "part":
            e = compile_expr(j[1])
            p = j[2]

            def part(s: State) -> Value | None:
                v = e(s)
                return None if v is None else read_part(p, v)

            return part
        case "lit":
            lit = parse_value(j[1])
            return lambda _s: lit
        case "who":
            who = WHO[j[1]]
            return lambda s: Value("seat", who(s.seat))
    raise ValueError(f"not an expression: {json.dumps(j)}")


def compile_call_class(j: Any) -> Callable[[Code], bool]:
    """Does a kind of call hold for `c` (`CallClass.holds`)?"""
    if j == "any":
        return lambda _c: True
    lvls = tuple(j[1])
    strains = tuple(parse_strain(x) for x in j[2])
    return lambda c: (
        is_bid(c) and (not lvls or level_of(c) in lvls) and (not strains or strain_of(c) in strains)
    )


def compile_among(j: Any) -> Callable[[State, Value], bool]:
    match j[0]:
        case "cls":
            holds = compile_call_class(j[1])
            return lambda _s, v: v.t in ("bid", "call") and holds(number(v))
        case "tag":
            tag = j[1]
            return lambda _s, v: v.t == "bid" and v.tag == tag
        case "team":
            t = j[1]
            return lambda s, v: v.t == "seat" and side_of(number(v)) == team_at(s.seat, t)
        case "strains":
            listed = tuple(parse_strain(x) for x in j[1])
            return lambda _s, v: v.t == "strain" and v.v in listed
        case "expr":
            e = compile_expr(j[1])

            def among(s: State, v: Value) -> bool:
                w = e(s)
                if w is None or not isinstance(w.v, tuple):
                    return False
                if v.t == "strain" and w.t == "strains":
                    return v.v in w.v
                if v.t == "name" and w.t == "names":
                    return v.v in w.v
                return False

            return among
    raise ValueError(f"not an among: {json.dumps(j)}")


def order_of(v: Value) -> int | None:
    """Where a value falls in order: counts by number, strains clubs to notrump."""
    return number(v) if v.t in ("nat", "strain") else None


def cmp_holds(op: str, a: Value, b: Value) -> bool:
    if op == "=":
        return a == b
    if op == "!=":
        return a != b
    x = order_of(a)
    y = order_of(b)
    if x is None or y is None:
        return False
    match op:
        case "<":
            return x < y
        case "<=":
            return x <= y
        case ">":
            return x > y
        case ">=":
            return x >= y
    return False


def chain(j: Any, op: str) -> list[Any]:
    """The guards a nest of `op` (`and` or `or`) joins, left to right."""
    if isinstance(j, list) and j[0] == op:
        return chain(j[1], op) + chain(j[2], op)
    return [j]


def compile_guard(j: Any) -> GuardFn:
    if j == "yes":
        return lambda _s: True
    match j[0]:
        case "and":
            every = tuple(compile_guard(x) for x in chain(j, "and"))

            def conj(s: State) -> bool:
                for g in every:
                    if not g(s):
                        return False
                return True

            return conj
        case "or":
            some = tuple(compile_guard(x) for x in chain(j, "or"))

            def disj(s: State) -> bool:
                for g in some:
                    if g(s):
                        return True
                return False

            return disj
        case "not":
            g = compile_guard(j[1])
            return lambda s: not g(s)
        case "holds":
            e = compile_expr(j[1])

            def holds(s: State) -> bool:
                v = e(s)
                return v is not None and not (v.t == "bool" and v.v is False)

            return holds
        case "cmp":
            op = j[1]
            a = compile_expr(j[2])
            b = compile_expr(j[3])

            def cmp(s: State) -> bool:
                x = a(s)
                y = b(s)
                return x is not None and y is not None and cmp_holds(op, x, y)

            return cmp
        case "mem":
            e = compile_expr(j[1])
            among = compile_among(j[2])

            def mem(s: State) -> bool:
                v = e(s)
                return v is not None and among(s, v)

            return mem
    raise ValueError(f"not a guard: {json.dumps(j)}")


# --- rules and systems (`Bid/Core/Rule.lean`) -------------------------------------


@dataclass(frozen=True, slots=True)
class Fixed:
    """A rule's call: always `call`."""

    call: Code


@dataclass(frozen=True, slots=True)
class Cheapest:
    """A rule's call: the `n`th cheapest bid in `strain` above the standing bid."""

    strain: int
    n: int


type CallPattern = Fixed | Cheapest


def call_at(s: State, p: CallPattern) -> Code | None:
    if isinstance(p, Fixed):
        return p.call
    seen = 0
    for b in range(BIDS):
        if strain_of(b) != p.strain:
            continue
        if s.standing is not None and not b > s.standing.bid:
            continue
        if seen == p.n:
            return b
        seen += 1
    return None


@dataclass(frozen=True, slots=True)
class Meaning:
    """What a rule says, in words (`Meaning`)."""

    shows: tuple[str, ...]
    denies: tuple[str, ...]
    why: str
    instruction: str
    alias: str
    convention: str


@dataclass(frozen=True, slots=True, eq=False)
class Rule:
    guard: GuardFn
    call: CallPattern
    needs: ByFit[Needs | None]
    catch_all: bool
    priority: int
    force: Force
    asking: str | None
    agree: int | None
    sets: tuple[str, ...]
    tag: str
    meaning: Meaning


@dataclass(frozen=True, slots=True, eq=False)
class Situation:
    guard: GuardFn
    fallback: bool
    is_partial: bool
    domain: Constraint
    rules: tuple[Rule, ...]


@dataclass(frozen=True, slots=True, eq=False)
class Rules:
    root: Situation
    situations: tuple[Situation, ...]
    max_depth: int


@dataclass(frozen=True, slots=True, eq=False)
class Offer:
    """A call the system offers, the rule that makes it, its tier, and the
    hands the rule needs there (`Offer`)."""

    rule: Rule
    call: Code
    tier: int
    needs: Constraint


@dataclass(frozen=True, slots=True, eq=False)
class Offers:
    """The offers at a position: `offers` in the order made, and again in the
    order `best` takes them (earlier tier, then higher priority, then first
    made); the catch-all; the domain (`Offers`)."""

    offers: tuple[Offer, ...]
    ranked: tuple[Offer, ...]
    catch_all: Offer | None
    domain: Constraint
    #: How many tiers the offers come from.
    tiers: int


def parse_rule(j: Any) -> Rule:
    p = j["call"]
    call: CallPattern = (
        Fixed(parse_call_json(p[1])) if p[0] == "fixed" else Cheapest(parse_strain(p[1]), p[2])
    )
    return Rule(
        guard=compile_guard(j["guard"]),
        call=call,
        needs=parse_by_fit(j["needs"], lambda x: None if x is None else parse_needs(x)),
        catch_all=j["catchAll"],
        priority=j["priority"],
        force=j["force"],
        asking=j["asking"],
        agree=None if j["agree"] is None else parse_suit(j["agree"]),
        sets=tuple(j["sets"]),
        tag=j["tag"],
        meaning=parse_meaning(j["meaning"]),
    )


def parse_meaning(j: Any) -> Meaning:
    return Meaning(
        shows=tuple(j["shows"]),
        denies=tuple(j["denies"]),
        why=j["why"],
        instruction=j["instruction"],
        alias=j["alias"],
        convention=j["convention"],
    )


def parse_situation(j: Any, rule: Callable[[Any], Rule]) -> Situation:
    return Situation(
        guard=compile_guard(j["guard"]),
        fallback=j["fallback"],
        is_partial=j["isPartial"],
        domain=parse_constraint(j["domain"]),
        rules=tuple(rule(r) for r in j["rules"]),
    )


def parse_rules(j: Any) -> Rules:
    """The system a decision table holds: pooled (`rules` holds each rule once
    and situations their places) or each situation with its rules written out."""
    rule: Callable[[Any], Rule] = parse_rule
    if "rules" in j:
        pool = [parse_rule(r) for r in j["rules"]]

        def look(i: Any) -> Rule:
            if not isinstance(i, int) or not 0 <= i < len(pool):
                raise ValueError(f"no rule at {i}")
            return pool[i]

        rule = look
    return Rules(
        root=parse_situation(j["root"], rule),
        situations=tuple(parse_situation(x, rule) for x in j["situations"]),
        max_depth=j["maxDepth"],
    )


def tiers(sys: Rules, s: State) -> list[Situation]:
    """The situations whose rules apply at `s`, in tiers (`System.tiers`)."""
    if finished(s) or s.depth >= sys.max_depth:
        return []
    if s.depth == 0:
        return [sys.root]

    def most(fallback: bool) -> Situation | None:
        return next((x for x in sys.situations if x.fallback == fallback and x.guard(s)), None)

    x = most(False)
    if x is not None:
        if not x.is_partial:
            return [x]
        f = most(True)
        return [x] if f is None else [x, f]
    f = most(True)
    return [] if f is None else [f]


def offers_at(sys: Rules, s: State, holdable: Mask) -> Offers:
    """The offers of the tiers at `s`, given the hands the seat can hold
    (`offersWith`, `offersOf`, `offerTier`)."""
    ts = tiers(sys, s)
    fit = fit_index(s.sides[side_of(s.seat)].fit)
    bounds: list[Bounds] = []

    def partner() -> Bounds:
        if not bounds:
            bounds.append(partner_bounds(s))
        return bounds[0]

    offers: list[Offer] = []
    catch_all: Offer | None = None
    taken: set[Code] = set()
    for tier, x in enumerate(ts):
        tier_offers: list[Offer] = []
        tier_catch: Offer | None = None
        for r in x.rules:
            c = call_at(s, r.call)
            if c is None:
                continue
            if not (r.guard(s) and legal(s, c)) or c in taken:
                continue
            if any(o.call == c for o in tier_offers):
                continue
            n = r.needs[fit]
            if n is None:
                continue
            needs = resolve_needs(n, partner)
            if r.catch_all:
                if tier_catch is None:
                    tier_catch = Offer(r, c, tier, needs)
                continue
            m = fast_mask(needs)
            if m == EMPTY or not m & holdable:
                continue
            tier_offers.append(Offer(r, c, tier, needs))
        catch_all = catch_all if catch_all is not None else tier_catch
        offers.extend(tier_offers)
        taken.update(o.call for o in tier_offers)
        if catch_all is not None:
            taken.add(catch_all.call)
    return Offers(tuple(offers), rank(offers), catch_all, ts[0].domain if ts else ANY, len(ts))


def rank(offers: Sequence[Offer]) -> tuple[Offer, ...]:
    """The offers in the order `best` takes them: the first that fits is the
    one that fits and no other fitting offer beats (`Offer.beats`: an earlier
    tier, or the same tier and a higher priority), the first made among
    equals."""
    return tuple(sorted(offers, key=lambda o: (o.tier, -o.rule.priority)))


def find_offer(o: Offers, call: Code) -> Offer | None:
    """The offer of `call`, if there is one (`Offers.find`)."""
    found = next((x for x in o.offers if x.call == call), None)
    if found is not None:
        return found
    return o.catch_all if o.catch_all is not None and o.catch_all.call == call else None


#: The bounds on where honours are of each term of a constraint that a class
#: meets otherwise: the constraint holds for the class at a placement whose
#: counts meet every bound of one of them.
type Checks = list[tuple[PlacedBound, ...]]


def checks_at(k: Constraint, i: int) -> Checks:
    """The checks of `k` for class `i`."""
    return [t.placed for t in k.terms if term_holds(t, i)]


def meets(checks: Checks, counts: tuple[int, ...]) -> bool:
    """Do the placed counts `counts` meet `checks`: `holds_at` at a placement
    with those counts?"""
    return any(all(contains(pb.range, counts[pb.placed.slot]) for pb in c) for c in checks)


def pick_class(
    o: Offers,
    candidates: Sequence[tuple[Offer, Checks]],
    catch_all: Checks,
    domain: Checks,
    dealable: bool,
    counts: tuple[int, ...],
) -> Offer | None:
    """The offer a class with placed counts `counts` takes (`pickClass`): the
    best that fits, else the catch-all if the hand is within its needs and the
    domain and the deck allows it. `candidates` are the ranked offers to try,
    each with its checks for the class; `catch_all` and `domain` are those of
    the catch-all and the domain."""
    for x, checks in candidates:
        if meets(checks, counts):
            return x
    c = o.catch_all
    if c is not None and meets(catch_all, counts) and meets(domain, counts) and dealable:
        return c
    return None


@dataclass(frozen=True, slots=True)
class Won:
    #: The classes whose best offer is one of the call's.
    picked: Mask
    #: The classes some offer takes.
    taken: Mask


def won_by(ranked: Sequence[Offer], call: Code, mask_of: Callable[[Constraint], Mask]) -> Won:
    """The classes whose best offer is one of `call`, and the classes some
    offer takes, given the masks `mask_of` reads."""
    taken = EMPTY
    picked = EMPTY
    for x in ranked:
        m = mask_of(x.needs)
        if x.call == call:
            picked |= m & ~taken
        taken |= m
    return Won(picked, taken)


def shown_in(o: Offers, dealable: Mask, holdable: Mask, call: Code) -> Mask:
    """The classes that show `call` at a position with offers `o` (`shownIn`,
    which `shownBy` is proved equal to). Where no offer asks where honours are,
    each class picks at the default placement, read off masks. Where one does,
    a class the seat can hold shows `call` if some placement picks it; only
    classes some term on where honours are can hold need their placements
    tried, each as the counts the placed metrics here read off it."""
    refined = any(has_placed(x.needs) for x in o.offers)
    if not refined:
        won = won_by(o.ranked, call, fast_mask)
        if o.catch_all is None or o.catch_all.call != call:
            return won.picked
        rest = default_mask(o.catch_all.needs) & default_mask(o.domain) & dealable
        return won.picked | (rest & ~won.taken)
    every = [o.domain, *(x.needs for x in o.offers)]
    if o.catch_all is not None:
        every.append(o.catch_all.needs)
    sensitive = EMPTY
    for k in every:
        sensitive |= placed_mask(k)
    won = won_by(o.ranked, call, fast_mask)
    shown = won.picked
    if o.catch_all is not None and o.catch_all.call == call:
        rest = fast_mask(o.catch_all.needs) & fast_mask(o.domain) & dealable
        shown |= rest & ~won.taken
    shown = shown & holdable & ~sensitive
    masks = [flags_of(fast_mask(x.needs)) for x in o.ranked]
    deal = flags_of(dealable)
    used = frozenset(pb.placed.slot for k in every for t in k.terms for pb in t.placed)
    more: list[int] = []
    for i in members(sensitive & holdable):
        candidates = [
            (x, checks_at(x.needs, i)) for x, m in zip(o.ranked, masks, strict=True) if m[i] == IN
        ]
        catch_all = [] if o.catch_all is None else checks_at(o.catch_all.needs, i)
        domain = checks_at(o.domain, i)
        d = deal[i] == IN
        for counts in placed_counts_of(i, used):
            picked = pick_class(o, candidates, catch_all, domain, d, counts)
            if picked is not None and picked.call == call:
                more.append(i)
                break
    return shown | mask_of_members(more)


def shows_suit_of(call: Code, needs: Constraint) -> int | None:
    """The suit a bid shows naturally: its own, when some term of what it
    needs asks four or more cards there (`showsSuitOf`)."""
    if not is_bid(call) or strain_of(call) == NOTRUMP:
        return None
    t = strain_of(call)
    shows = any(
        b.metric == M_LENGTH + t and b.range.min is not None and b.range.min >= NATURAL_LENGTH
        for term in needs.terms
        for b in term.bounds
    )
    return t if shows else None


def advance(sys: Rules, s: State, call: Code) -> State:
    """The state after `call` (`System.advance`)."""
    if call == PASS and s.standing is None:
        return replace(start(lho(s.seat)), leading_passes=s.leading_passes + 1)
    holdable = dealable(s)
    offers = offers_at(sys, s, holdable)
    o = find_offer(offers, call)
    if o is None:
        return step(s, call, plain_effects(FULL))
    r = o.rule
    return step(
        s,
        call,
        Effects(
            shows=shown_in(offers, holdable, holdable, call),
            force=r.force,
            asking=r.asking,
            agree=r.agree,
            shows_suit=shows_suit_of(call, o.needs),
            sets=r.sets,
            tag=r.tag,
        ),
    )


# --- what a call says (`Bid/Build/When.lean`, `Bid/Build/Write.lean`) -------------


@dataclass(frozen=True, slots=True)
class QMetric:
    metric: Metric


@dataclass(frozen=True, slots=True)
class QPlaced:
    placed: Placed


@dataclass(frozen=True, slots=True)
class QLonger:
    longer: Longer


@dataclass(frozen=True, slots=True)
class QNote:
    text: str


#: What an atom bounds: a metric, where honours are, a suit comparison, or a
#: note (`Quantity`).
type Quantity = QMetric | QPlaced | QLonger | QNote


@dataclass(frozen=True, slots=True)
class Atom:
    """A quantity and its range; a comparison or a note has none (`Atom`)."""

    q: Quantity
    range: Range | None


METRIC_NAMES: tuple[tuple[str, int | None], ...] = (
    ("hcp", None), ("tp", None), ("sp", 0), ("sp", 1), ("sp", 2), ("sp", 3), ("r20", None),
    ("len", 0), ("len", 1), ("len", 2), ("len", 3), ("short", None), ("dbl", None),
    ("aces", None), ("kings", None), ("qj", None),
)  # fmt: skip
PLACED_NAMES = {"top": "top", "ak": "ak", "sideAk": "sideak"}


def quantity_name(q: Quantity) -> tuple[str, ...]:
    """The fixed order factoring reads quantities in: by name, then suit
    (`Quantity.name`)."""
    match q:
        case QMetric(m):
            name, suit = METRIC_NAMES[m]
            return (name, "" if suit is None else SUIT_LETTERS[suit])
        case QPlaced(p):
            return (PLACED_NAMES[p.kind], SUIT_LETTERS[p.suit])
        case QLonger(x):
            return (
                "longer",
                SUIT_LETTERS[x.longer],
                SUIT_LETTERS[x.shorter],
                "=" if x.or_equal else "",
            )
        case QNote(text):
            return ("note", text)


def dedupe[T](xs: Iterable[T]) -> list[T]:
    """The first of each run of equal items, in order (`dedupe`)."""
    out: list[T] = []
    for x in xs:
        if x not in out:
            out.append(x)
    return out


def canon(xs: Iterable[Atom]) -> list[Atom]:
    """Atoms in one fixed order, by quantity, so equal sets are equal lists
    (`canon`)."""
    return sorted(xs, key=lambda a: quantity_name(a.q))


def meet(a: Range, b: Range) -> Range | None:
    """The values two ranges share, if any (`Range.meet`)."""
    lo = (
        max(a.min, b.min)
        if a.min is not None and b.min is not None
        else (a.min if a.min is not None else b.min)
    )
    hi = (
        min(a.max, b.max)
        if a.max is not None and b.max is not None
        else (a.max if a.max is not None else b.max)
    )
    return None if lo is not None and hi is not None and lo > hi else Range(lo, hi)


def normal_term(t: Term) -> list[Atom] | None:
    """A term's atoms in normal form: each quantity's ranges intersected, each
    comparison and note once; None if two ranges on one quantity do not meet
    (`normalTerm`)."""
    ranged: list[tuple[Quantity, Range]] = [(QMetric(b.metric), b.range) for b in t.bounds]
    ranged += [(QPlaced(x.placed), x.range) for x in t.placed]
    merged: dict[Quantity, Range] = {}
    for q, r in ranged:
        held = merged.get(q)
        if held is None:
            merged[q] = r
            continue
        m = meet(held, r)
        if m is None:
            return None
        merged[q] = m
    return canon(
        [Atom(q, r) for q, r in merged.items()]
        + [Atom(QLonger(x), None) for x in dedupe(t.longer)]
        + [Atom(QNote(n), None) for n in dedupe(t.notes)]
    )


@dataclass(slots=True)
class WhenBuild:
    """A `when` as it is built (`When`): a range per key, per suit for those by
    suit, the trump with those counted for one."""

    hcp: Range | None = None
    total_points: Range | None = None
    support_points: tuple[int, Range] | None = None
    rule_of_20: Range | None = None
    length: list[Range | None] = field(default_factory=lambda: [None] * SUIT_COUNT)
    shortness: Range | None = None
    doubletons: Range | None = None
    aces: Range | None = None
    kings: Range | None = None
    qj: Range | None = None
    top: list[Range | None] = field(default_factory=lambda: [None] * SUIT_COUNT)
    ak: list[Range | None] = field(default_factory=lambda: [None] * SUIT_COUNT)
    side_ak: tuple[int, Range] | None = None
    longer: list[Longer] = field(default_factory=list)
    notes: list[str] = field(default_factory=list)
    any_of: list[WhenBuild] | None = None
    all_of: list[WhenBuild] = field(default_factory=list)


#: The plain keys of a `When`, by metric.
PLAIN_KEYS = {
    M_HCP: "hcp", M_TOTAL: "total_points", M_R20: "rule_of_20", M_SHORTNESS: "shortness",
    M_DOUBLETONS: "doubletons", M_ACES: "aces", M_KINGS: "kings", M_QJ: "qj",
}  # fmt: skip


def put(w: WhenBuild, free: bool, set_: Callable[[WhenBuild], None]) -> None:
    """`w` with a range set by `set_` if its key is `free`, else with one more
    group of `allOf` that has only that range (`When.put`)."""
    if free:
        set_(w)
        return
    g = WhenBuild()
    set_(g)
    w.all_of.append(g)


def add_atom(w: WhenBuild, a: Atom) -> None:
    """`w` with one more atom (`When.add`)."""
    q, r = a.q, a.range
    match q:
        case QLonger(x):
            w.longer.append(x)
            return
        case QNote(text):
            w.notes.append(text)
            return
        case _ if r is None:
            return
        case QPlaced(p) if p.kind == "sideAk":
            put(w, w.side_ak is None, lambda v: setattr(v, "side_ak", (p.suit, r)))
        case QPlaced(p):
            put(
                w,
                getattr(w, p.kind)[p.suit] is None,
                lambda v: getattr(v, p.kind).__setitem__(p.suit, r),
            )
        case QMetric(m) if M_SP <= m < M_SP + SUIT_COUNT:
            put(w, w.support_points is None, lambda v: setattr(v, "support_points", (m - M_SP, r)))
        case QMetric(m) if M_LENGTH <= m < M_LENGTH + SUIT_COUNT:
            put(w, w.length[m - M_LENGTH] is None, lambda v: v.length.__setitem__(m - M_LENGTH, r))
        case QMetric(m):
            key = PLAIN_KEYS[m]
            put(w, getattr(w, key) is None, lambda v: setattr(v, key, r))


def longer_text(x: Longer) -> str:
    """A comparison as text, `H>S` or `H>=S` (`longerText`)."""
    return SUIT_LETTERS[x.longer] + (">=" if x.or_equal else ">") + SUIT_LETTERS[x.shorter]


def term_when(atoms: Iterable[Atom]) -> WhenBuild:
    """A term's `when`: its atoms, the comparisons in the order of their text
    (`termWhen`)."""
    w = WhenBuild()
    for a in atoms:
        add_atom(w, a)
    w.longer.sort(key=longer_text)
    return w


def project(t: Sequence[Atom], keys: Sequence[Quantity]) -> list[Atom]:
    return [a for a in t if a.q in keys]


def is_product(terms: Sequence[Sequence[Atom]], groups: Sequence[Sequence[Quantity]]) -> bool:
    """Are the terms every combination of their projections on the groups
    (`isProduct`)?"""
    count = 1
    for g in groups:
        count *= len(dedupe(project(t, g) for t in terms))
    return count == len(terms)


def groups_of(terms: Sequence[Sequence[Atom]]) -> list[list[Quantity]]:
    """The quantities in groups that vary independently (`groups`)."""
    keys = sorted(dedupe(a.q for t in terms for a in t), key=quantity_name)
    parent = {k: k for k in keys}

    def find(k: Quantity) -> Quantity:
        for _ in keys:
            p = parent.get(k)
            if p is None or p == k:
                break
            k = p
        return k

    for i, a in enumerate(keys):
        for b in keys[i + 1 :]:
            if find(a) == find(b):
                continue
            pab = dedupe(project(t, [a, b]) for t in terms)
            if not is_product(pab, [[a], [b]]):
                parent[find(b)] = find(a)
    by_root: dict[Quantity, list[Quantity]] = {}
    for k in keys:
        by_root.setdefault(find(k), []).append(k)
    gs = list(by_root.values())
    return gs if is_product(terms, gs) else [keys]


def at_least(held: int | None, bound: int | None) -> bool:
    return bound is None or (held is not None and held >= bound)


def at_most(held: int | None, bound: int | None) -> bool:
    return bound is None or (held is not None and held <= bound)


def bound_fits(bound: Range | None, held: Range | None) -> bool:
    """Does a bound `held` meet `bound` at least as tightly (`fits`)?"""
    if bound is None:
        return True
    return held is not None and at_least(held.min, bound.min) and at_most(held.max, bound.max)


def within(narrow: Sequence[Atom], broad: Sequence[Atom]) -> bool:
    """Does every hand `narrow` admits meet `broad` (`within`)?"""
    held = {a.q: a.range for a in reversed(narrow)}
    return all(x.q in held and bound_fits(x.range, held[x.q]) for x in broad)


def drop_covered(terms: Sequence[Sequence[Atom]]) -> list[Sequence[Atom]]:
    """The terms less any a broader one admits (`dropCovered`)."""

    def beats(u: int, t: int) -> bool:
        return u != t and within(terms[t], terms[u]) and (not within(terms[u], terms[t]) or u < t)

    return [x for t, x in enumerate(terms) if not any(beats(u, t) for u in range(len(terms)))]


def combos[T](ls: Sequence[Sequence[T]]) -> list[list[T]]:
    """Every way to take one of each list (`combos`)."""
    if not ls:
        return [[]]
    rest = combos(ls[1:])
    return [[x, *r] for x in ls[0] for r in rest]


def factors(rest: Sequence[Sequence[Atom]], choices: Sequence[Sequence[Sequence[Atom]]]) -> bool:
    """Does every way to take one case of each choice cover a term (`factors`)?"""
    return all(any(all(any(a in c for c in cs) for a in t) for t in rest) for cs in combos(choices))


#: The HCP no hand has: an unsatisfiable `when` asks for at least this.
UNSATISFIABLE_HCP = 99


def when_of(k: Constraint) -> WhenBuild:
    """The `when` of a constraint (`whenOf`)."""
    terms = drop_covered(dedupe(t for t in map(normal_term, k.terms) if t is not None))
    if not terms:
        return WhenBuild(hcp=Range(UNSATISFIABLE_HCP, None), notes=["unsatisfiable"])
    shared = [a for a in terms[0] if all(a in t for t in terms)]
    rest = dedupe([a for a in t if a not in shared] for t in terms)
    w = term_when(shared)
    if len(rest) <= 1:
        return w
    choices = [dedupe(project(t, g) for t in rest) for g in groups_of(rest)]
    if not factors(rest, choices):
        w.any_of = [term_when(t) for t in rest]
    elif len(choices) == 1:
        w.any_of = [term_when(t) for t in choices[0]]
    else:
        w.all_of += [WhenBuild(any_of=[term_when(t) for t in cs]) for cs in choices]
    return w


#: A value as JSON holds it.
type Json = bool | int | str | list[Json] | dict[str, Json] | None


def limits(r: Range) -> dict[str, Json]:
    out: dict[str, Json] = {}
    if r.min is not None:
        out["min"] = r.min
    if r.max is not None:
        out["max"] = r.max
    return out


def when_json(w: WhenBuild) -> dict[str, Json]:
    """A `when` as `bidc` writes it, each key it has in a fixed order
    (`When.toJson`)."""
    out: dict[str, Json] = {}

    def range_(k: str, r: Range | None) -> None:
        if r is not None:
            out[k] = limits(r)

    def suits(k: str, rs: Sequence[Range | None]) -> None:
        e: dict[str, Json] = {SUIT_LETTERS[s]: limits(r) for s, r in enumerate(rs) if r is not None}
        if e:
            out[k] = e

    def trump(k: str, r: tuple[int, Range] | None) -> None:
        if r is not None:
            out[k] = {"trump": SUIT_LETTERS[r[0]], **limits(r[1])}

    range_("hcp", w.hcp)
    range_("totalPoints", w.total_points)
    trump("supportPoints", w.support_points)
    range_("ruleOf20", w.rule_of_20)
    suits("length", w.length)
    range_("shortness", w.shortness)
    range_("doubletons", w.doubletons)
    range_("aces", w.aces)
    range_("kings", w.kings)
    range_("qj", w.qj)
    suits("top", w.top)
    suits("ak", w.ak)
    trump("sideAk", w.side_ak)
    if w.longer:
        out["longer"] = [
            {
                "longer": SUIT_LETTERS[x.longer],
                "shorter": SUIT_LETTERS[x.shorter],
                **({"orEqual": True} if x.or_equal else {}),
            }
            for x in w.longer
        ]
    if w.notes:
        out["notes"] = list(w.notes)
    if w.any_of is not None:
        out["anyOf"] = [when_json(v) for v in w.any_of]
    if w.all_of:
        out["allOf"] = [when_json(v) for v in w.all_of]
    return out


def call_json(c: Code) -> dict[str, Json]:
    """A call as `bidc` writes it (`callJson`)."""
    if is_bid(c):
        return {"kind": "bid", "level": level_of(c), "strain": STRAIN_LETTERS[strain_of(c)]}
    return {"kind": "pass" if c == PASS else "double" if c == DOUBLE else "redouble"}


SUIT_SYMBOLS = ("♣", "♦", "♥", "♠")


def call_display(c: Code) -> str:
    """A call as people read it: `2♣`, `1NT`, `Pass`, `X`, `XX` (`callDisplay`)."""
    if is_bid(c):
        return f"{level_of(c)}{'NT' if strain_of(c) == NOTRUMP else SUIT_SYMBOLS[strain_of(c)]}"
    return "Pass" if c == PASS else "X" if c == DOUBLE else "XX"


#: How far a tier's priorities sit below the tier before it (`tierStep`).
TIER_STEP = 1000


@dataclass(frozen=True, slots=True)
class CallOption:
    """A call the system makes at a position, and what it means there
    (`Node`): the hands it needs, its text, and its priority."""

    call: Call
    when: When
    display: str
    promises: tuple[str, ...]
    denies: tuple[str, ...]
    why: str
    convention: str
    instruction: str
    priority: int

    def to_json(self) -> dict[str, Json]:
        """As `bidc build` writes a node (`Node.meaningFields`)."""
        out: dict[str, Json] = {
            "call": call_json(code_of(self.call)),
            "when": cast(dict[str, Json], self.when),
            "display": self.display,
            "promises": list(self.promises),
        }
        if self.denies:
            out["denies"] = list(self.denies)
        if self.why:
            out["why"] = self.why
        if self.convention:
            out["conventionId"] = self.convention
        if self.instruction:
            out["instruction"] = self.instruction
        if self.priority:
            out["priority"] = self.priority
        return out


def meaning_of(o: Offers, x: Offer, is_catch_all: bool) -> CallOption:
    """The meaning of offer `x` among offers `o`, the catch-all or not
    (`expansionOf`, `Node`)."""
    m = x.rule.meaning
    priority = (
        x.rule.priority - TIER_STEP * (o.tiers - 1) * 2
        if is_catch_all
        else x.rule.priority - TIER_STEP * x.tier
    )
    return CallOption(
        call=CALLS[x.call],
        when=When() if is_catch_all else cast(When, when_json(when_of(x.needs))),
        display=m.alias or call_display(x.call),
        promises=m.shows,
        denies=m.denies,
        why=m.why,
        convention=m.convention,
        instruction=m.instruction,
        priority=priority,
    )


# --- hands ------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class HandFacts:
    """A hand as its class's index and its placement (`classOfCards`)."""

    index: int
    placement: Placement


#: Each honour's rank, with what it adds to the HCP, the aces, the kings and
#: its suit's holding.
HONOUR_OF_RANK: dict[Rank, Honour] = dict(
    zip((Rank.ACE, Rank.KING, Rank.QUEEN, Rank.JACK), HONOURS, strict=True)
)


def hand_of(cards: Iterable[Card]) -> HandFacts:
    """The class and placement of thirteen distinct cards; a card given as its
    two letters is read as one. Raises `ValueError` on anything else."""
    held = [Card(c) for c in cards]
    if len(held) != HAND_SIZE or len(set(held)) != HAND_SIZE:
        raise ValueError(f"a hand is {HAND_SIZE} distinct cards: {' '.join(held)}")
    length = [0] * SUIT_COUNT
    placement = [0] * SUIT_COUNT
    hcp = 0
    aces = 0
    kings = 0
    for card in held:
        t = card.suit.order
        length[t] += 1
        h = HONOUR_OF_RANK.get(card.rank)
        if h is not None:
            hcp += h.hcp
            aces += h.ace
            kings += h.king
            placement[t] |= h.held
    index = U.index.get(class_key(length[0], length[1], length[2], hcp, aces, kings))
    if index is None:
        raise ValueError(f"no class for {' '.join(held)}")
    return HandFacts(index, (placement[0], placement[1], placement[2], placement[3]))


# --- the bidder -------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class SystemEntry:
    """A compiled system as its index names it: its id, title and summary, and
    where its class is, imported only when the system is loaded."""

    id: str
    title: str
    summary: str
    #: The module holding the class, and the class's name.
    module: str
    name: str

    def load(self) -> System:
        """The system: its module imported, its class built."""
        return getattr(importlib.import_module(self.module), self.name)()


def load_emitted(folder: Path) -> dict[str, SystemEntry]:
    """The systems in the modules `bidc emit --python-out` wrote to `folder`,
    by id: its index, imported as a package of its own, wherever it is."""
    index = folder / "index.py"
    if not index.is_file():
        raise FileNotFoundError(f"no {index}; run `bidc emit --python-out {folder}`")
    package = f"_bid_systems_{abs(hash(str(folder.resolve())))}"
    if package not in sys.modules:
        spec = importlib.machinery.ModuleSpec(package, None, is_package=True)
        spec.submodule_search_locations = [str(folder)]
        sys.modules[package] = importlib.util.module_from_spec(spec)
    entries: list[SystemEntry] = importlib.import_module(f"{package}.index").SYSTEMS
    return {e.id: e for e in entries}


#: The most auctions whose states a bidder keeps.
STATE_CACHE_SIZE = 4096


class System:
    """A bidding system: the calls it makes, and what each means. Each system
    `bidc` compiles is a subclass of this, `Sayc` for `sayc`, holding its
    decision table and naming itself."""

    #: The system's id, title and summary, as its `.bid` files give them.
    id: ClassVar[str] = ""
    title: ClassVar[str] = ""
    summary: ClassVar[str] = ""

    def __init__(self, table: Any = None) -> None:
        """The system in a parsed decision table; by default, the class's
        own (`table_text`)."""
        self.rules = parse_rules(json.loads(self.table_text()) if table is None else table)
        self._states: dict[tuple[Code, ...], State] = {}

    @classmethod
    def table_text(cls) -> str:
        """The system's decision table, as JSON text: a compiled system's
        module reads it from the file beside it."""
        raise NotImplementedError(f"{cls.__name__} holds no decision table")

    def replay(self, auction: Sequence[Code]) -> State:
        """The state after `auction`, North dealing, passes before the first
        bid left out (`System.replay`); each prefix's state is kept for the
        next auction."""
        i = 0
        while i < len(auction) and auction[i] == PASS:
            i += 1
        s = start(NORTH)
        key: tuple[Code, ...] = ()
        for c in auction[i:]:
            key = (*key, c)
            known = self._states.get(key)
            if known is not None:
                s = known
                continue
            s = advance(self.rules, s, c)
            if len(self._states) >= STATE_CACHE_SIZE:
                self._states.clear()
            self._states[key] = s
        return s

    def bid(self, auction: Sequence[Call], hand: Iterable[Card]) -> Call | None:
        """The call the system makes after `auction` holding `hand`, or None
        where it has none (`System.bidAfter`). Raises `ValueError` on a hand
        that is not thirteen distinct cards."""
        facts = hand_of(hand)
        s = self.replay([code_of(c) for c in auction])
        o = offers_at(self.rules, s, dealable(s))
        for x in o.ranked:
            if holds_at(x.needs, facts.index, facts.placement):
                return CALLS[x.call]
        return None if o.catch_all is None else CALLS[o.catch_all.call]

    def choose(self, auction: Sequence[Call], hand: Iterable[Card]) -> Choice:
        """The call the system makes after `auction` holding `hand`, as `bid`,
        with what its rule says; a pass, not found, where the system has
        none."""
        facts = hand_of(hand)
        s = self.replay([code_of(c) for c in auction])
        o = offers_at(self.rules, s, dealable(s))
        path = position(auction)
        x = next(
            (x for x in o.ranked if holds_at(x.needs, facts.index, facts.placement)), o.catch_all
        )
        if x is None:
            return Choice(calls.PASS, path, False)
        m = x.rule.meaning
        return Choice(CALLS[x.call], path, True, m.why, m.shows, m.convention or None)

    def _made(self, auction: Sequence[Call]) -> Iterator[tuple[Offers, Offer, bool]]:
        """The offers after `auction` some hand the seat can hold takes, in
        the order `bidc build` writes them, each with whether it is the
        catch-all. None after passes alone: the position after them is the
        opening position, from a later seat."""
        if auction and all(c == calls.PASS for c in auction):
            return
        s = self.replay([code_of(c) for c in auction])
        holdable = dealable(s)
        o = offers_at(self.rules, s, holdable)
        items = [(x, False) for x in o.offers]
        if o.catch_all is not None:
            items.append((o.catch_all, True))
        for x, is_catch_all in items:
            if shown_in(o, holdable, holdable, x.call) & holdable:
                yield o, x, is_catch_all

    def calls(self, auction: Sequence[Call]) -> list[CallOption]:
        """Each call the system makes after `auction` for some hand the seat
        can hold, with what it means there: the children of the auction's node
        in `bidc build`'s tree, in their order."""
        return [meaning_of(o, x, is_catch_all) for o, x, is_catch_all in self._made(auction)]

    def has_calls(self, auction: Sequence[Call]) -> bool:
        """Does the system make any call after `auction`: is `calls` not
        empty?"""
        return next(self._made(auction), None) is not None
