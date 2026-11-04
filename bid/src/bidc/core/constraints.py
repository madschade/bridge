"""Hand constraints: symbolic for export, bitsets for proof.

A constraint has two faces and the compiler relies on both agreeing:

  * **Symbolic** — a disjunctive normal form (a list of `Term`s, each a
    conjunction of atoms), written out by `to_json` as a row's `when`.

  * **Bitset** — an exact mask over the hand classes: the union of the
    term masks, each the intersection of cached per-atom masks. All proof
    obligations are bitwise ops on these.

The two faces are derived from one source, so a rule cannot say one thing to
the author and another to a consumer. `notes` are text for people: they
contribute nothing to the mask and are carried through to `when` as text.

Most atoms are facts of a coarse hand class (`hands.py`). Three are not —
`top`, `ak` and `side-ak` say which suit an honour is in. A constraint holding
one is exact only over a position's refined universe (`honours.Local`, via
`local_mask`); its coarse `mask` ignores those atoms, which makes it a superset
of the hands it admits — fine for a quick "can this seat hold it at all", never
used for a proof.
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass, field, replace
from enum import Enum, StrEnum, auto
from functools import cache
from typing import Any, Final, Literal

from bridgetypes.when import Limits, LongerThan, TrumpLimits, When

from .hands import SUITS, HandClass, full_mask, mask_where, metric_bytes, metric_mask
from .honours import Local

# --- Metrics ----------------------------------------------------------------


class _Key(StrEnum):
    """A metric, indistinguishable from its key in every output, `repr`
    included: factoring for export orders a term's quantities by `repr`."""

    def __repr__(self) -> str:
        return repr(self.value)


class Metric(_Key):
    """A whole-hand quantity a `Range` bounds. The value is its key among the
    hand-class metrics (`metric_mask`) and among a term's atoms."""

    HCP = "hcp"
    TOTAL_POINTS = "tp"
    RULE_OF_20 = "r20"
    SHORTNESS = "short"
    DOUBLETONS = "dbl"
    ACES = "aces"
    KINGS = "kings"

    @property
    def field(self) -> str:
        """The `Term` field that holds this metric's range."""
        return _FIELD[self]


class SuitMetric(_Key):
    """A quantity bounded suit by suit: a `Range` for each suit it names. For
    support points and `side-ak` the suit is the trump suit."""

    LENGTH = "len"
    SUPPORT_POINTS = "sp"
    TOP = "top"
    AK = "ak"
    SIDE_AK = "sideak"

    @property
    def field(self) -> str:
        """The `Term` field that holds this metric's ranges."""
        return _FIELD[self]


_FIELD: dict[Metric | SuitMetric, str] = {
    Metric.HCP: "hcp",
    Metric.TOTAL_POINTS: "total_points",
    Metric.RULE_OF_20: "rule_of_20",
    Metric.SHORTNESS: "shortness",
    Metric.DOUBLETONS: "doubletons",
    Metric.ACES: "aces",
    Metric.KINGS: "kings",
    SuitMetric.LENGTH: "length",
    SuitMetric.SUPPORT_POINTS: "support_points",
    SuitMetric.TOP: "top",
    SuitMetric.AK: "ak",
    SuitMetric.SIDE_AK: "side_ak",
}

# --- Atoms ----------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class Range:
    """A closed interval with optional bounds. `None` means unbounded."""

    min: int | None = None
    max: int | None = None

    def contains(self, v: int) -> bool:
        if self.min is not None and v < self.min:
            return False
        return not (self.max is not None and v > self.max)

    def intersect(self, other: Range) -> Range | None:
        lo = _max_opt(self.min, other.min)
        hi = _min_opt(self.max, other.max)
        if lo is not None and hi is not None and lo > hi:
            return None  # empty
        return Range(lo, hi)

    def shift(self, d: int) -> Range:
        """Both bounds moved by `d`, for a partnership total resolved against a
        known part. A floor at or below zero is no floor. A ceiling below zero is
        kept: it admits no hand, which is the honest reading."""
        lo = None if self.min is None or self.min + d <= 0 else self.min + d
        hi = None if self.max is None else self.max + d
        return Range(lo, hi)

    def to_json(self) -> Limits:
        out: Limits = {}
        if self.min is not None:
            out["min"] = self.min
        if self.max is not None:
            out["max"] = self.max
        return out

    def __str__(self) -> str:
        if self.min is not None and self.max is not None:
            return f"{self.min}-{self.max}" if self.min != self.max else str(self.min)
        if self.min is not None:
            return f"{self.min}+"
        if self.max is not None:
            return f"<={self.max}"
        return "any"


def _max_opt(a: int | None, b: int | None) -> int | None:
    return b if a is None else a if b is None else max(a, b)


def _min_opt(a: int | None, b: int | None) -> int | None:
    return b if a is None else a if b is None else min(a, b)


@dataclass(frozen=True, slots=True)
class Longer:
    """`longer` has strictly more cards than `shorter` (or >= if or_equal)."""

    longer: str
    shorter: str
    or_equal: bool = False

    def holds(self, hc: HandClass) -> bool:
        a, b = hc.length(self.longer), hc.length(self.shorter)
        return a >= b if self.or_equal else a > b

    def to_json(self) -> LongerThan:
        out: LongerThan = {"longer": self.longer, "shorter": self.shorter}
        if self.or_equal:
            out["orEqual"] = True
        return out

    def __str__(self) -> str:
        return f"{self.longer}{'>=' if self.or_equal else '>'}{self.shorter}"


# --- Terms ----------------------------------------------------------------


#: Ranges by suit, in suit order: `(("H", Range(4, None)),)`.
Suited = tuple[tuple[str, Range], ...]


@dataclass(frozen=True, slots=True)
class Term:
    """A conjunction of atoms. Every field is optional."""

    hcp: Range | None = None
    total_points: Range | None = None
    #: Support points, per trump suit: a hand can be described in more than one
    #: (the `sp` it shows for diamonds and the `sp` it shows for spades).
    support_points: tuple[tuple[str, Range], ...] = ()
    rule_of_20: Range | None = None
    length: tuple[tuple[str, Range], ...] = ()
    shortness: Range | None = None
    #: How many suits are exactly two long — `balanced` allows at most one.
    doubletons: Range | None = None
    #: How many aces, and kings, the hand holds: Blackwood and its kin.
    aces: Range | None = None
    kings: Range | None = None
    #: Where the top honours are, per suit: how many of its ace, king and queen
    #: (`top`), and of its ace and king (`ak`); and aces and kings outside a
    #: trump suit (`side_ak`, keyed by that suit). Refined-universe atoms.
    top: tuple[tuple[str, Range], ...] = ()
    ak: tuple[tuple[str, Range], ...] = ()
    side_ak: tuple[tuple[str, Range], ...] = ()
    longer: tuple[Longer, ...] = ()
    notes: tuple[str, ...] = ()

    @staticmethod
    def of(
        ranges: Mapping[Metric, Range] | None = None,
        suited: Mapping[SuitMetric, Suited] | None = None,
        longer: tuple[Longer, ...] = (),
        notes: tuple[str, ...] = (),
    ) -> Term:
        """The term bounding each metric given, and nothing else."""
        fields: dict[str, Any] = {m.field: r for m, r in (ranges or {}).items()}
        fields |= {m.field: pairs for m, pairs in (suited or {}).items()}
        return Term(**fields, longer=longer, notes=notes)

    def range(self, m: Metric) -> Range | None:
        return getattr(self, m.field)

    def suited(self, m: SuitMetric) -> Suited:
        return getattr(self, m.field)

    def has_honours(self) -> bool:
        """Does this term say which suit an honour is in?"""
        return bool(self.top or self.ak or self.side_ak)

    def coarse(self) -> Term:
        """This term without its refined-universe atoms."""
        return replace(self, top=(), ak=(), side_ak=()) if self.has_honours() else self

    # -- evaluation --

    def holds(self, hc: HandClass) -> bool:
        if self.hcp and not self.hcp.contains(hc.hcp):
            return False
        if self.total_points and not self.total_points.contains(hc.total_points()):
            return False
        for trump, rng in self.support_points:
            if not rng.contains(hc.support_points(trump)):
                return False
        if self.rule_of_20 and not self.rule_of_20.contains(hc.rule_of_20()):
            return False
        for suit, rng in self.length:
            if not rng.contains(hc.length(suit)):
                return False
        if self.shortness and not self.shortness.contains(hc.shortest):
            return False
        if self.doubletons and not self.doubletons.contains(hc.doubletons):
            return False
        if self.aces and not self.aces.contains(hc.aces):
            return False
        if self.kings and not self.kings.contains(hc.kings):
            return False
        # `top`, `ak` and `side_ak` are not facts of a coarse class: they are
        # evaluated over a position's refined universe (`local_mask`), not here.
        # `notes` contribute nothing: they are text for people.
        return all(lg.holds(hc) for lg in self.longer)

    # -- algebra --

    def length_map(self) -> dict[str, Range]:
        return dict(self.length)

    def conjoin(self, other: Term) -> Term | None:
        """Intersect two terms. Returns None if trivially unsatisfiable."""
        hcp = _isect(self.hcp, other.hcp)
        if hcp is _EMPTY:
            return None
        tp = _isect(self.total_points, other.total_points)
        if tp is _EMPTY:
            return None
        r20 = _isect(self.rule_of_20, other.rule_of_20)
        if r20 is _EMPTY:
            return None
        short = _isect(self.shortness, other.shortness)
        if short is _EMPTY:
            return None
        dbl = _isect(self.doubletons, other.doubletons)
        if dbl is _EMPTY:
            return None
        aces = _isect(self.aces, other.aces)
        if aces is _EMPTY:
            return None
        kings = _isect(self.kings, other.kings)
        if kings is _EMPTY:
            return None

        # Per trump suit, like lengths: the same suit intersects, different
        # suits sit side by side. (Treating two suits as a contradiction would
        # drop hands that hold both — and with them the floors built on them.)
        sps = dict(self.support_points)
        for trump, rng in other.support_points:
            if trump in sps:
                merged = sps[trump].intersect(rng)
                if merged is None:
                    return None
                sps[trump] = merged
            else:
                sps[trump] = rng

        lens = self.length_map()
        for suit, rng in other.length:
            if suit in lens:
                merged = lens[suit].intersect(rng)
                if merged is None:
                    return None
                lens[suit] = merged
            else:
                lens[suit] = rng

        top = _merge_by_suit(self.top, other.top)
        ak = _merge_by_suit(self.ak, other.ak)
        side_ak = _merge_by_suit(self.side_ak, other.side_ak)
        if top is None or ak is None or side_ak is None:
            return None

        return Term(
            hcp=hcp,
            total_points=tp,
            support_points=tuple((t, sps[t]) for t in SUITS if t in sps),
            rule_of_20=r20,
            length=tuple((s, lens[s]) for s in SUITS if s in lens),
            shortness=short,
            doubletons=dbl,
            aces=aces,
            kings=kings,
            top=top,
            ak=ak,
            side_ak=side_ak,
            longer=_dedup(self.longer + other.longer),
            notes=_dedup(self.notes + other.notes),
        )

    # -- export --

    def to_json(self) -> When:
        out: When = {}
        if self.hcp:
            out["hcp"] = self.hcp.to_json()
        if self.total_points:
            out["totalPoints"] = self.total_points.to_json()
        if len(self.support_points) > 1:
            # The output format carries one trump suit per term. A rule's own
            # constraint names one; two arise only by conjunction, which is
            # never exported.
            raise ValueError(f"a term with support points in two suits: {self}")
        for trump, rng in self.support_points:
            out["supportPoints"] = _trump_limits(trump, rng)
        if self.rule_of_20:
            out["ruleOf20"] = self.rule_of_20.to_json()
        if self.length:
            out["length"] = {s: r.to_json() for s, r in self.length}
        if self.shortness:
            out["shortness"] = self.shortness.to_json()
        if self.doubletons:
            out["doubletons"] = self.doubletons.to_json()
        if self.aces:
            out["aces"] = self.aces.to_json()
        if self.kings:
            out["kings"] = self.kings.to_json()
        if self.top:
            out["top"] = {s: r.to_json() for s, r in self.top}
        if self.ak:
            out["ak"] = {s: r.to_json() for s, r in self.ak}
        if len(self.side_ak) > 1:
            raise ValueError(f"a term with side honours for two trump suits: {self}")
        for trump, rng in self.side_ak:
            out["sideAk"] = _trump_limits(trump, rng)
        if self.longer:
            out["longer"] = [lg.to_json() for lg in self.longer]
        if self.notes:
            out["notes"] = list(_dedup(self.notes))
        return out

    def __str__(self) -> str:
        parts: list[str] = []
        if self.hcp:
            parts.append(f"hcp {self.hcp}")
        if self.total_points:
            parts.append(f"tp {self.total_points}")
        for trump, rng in self.support_points:
            parts.append(f"sp({trump}) {rng}")
        if self.rule_of_20:
            parts.append(f"r20 {self.rule_of_20}")
        for s, r in self.length:
            parts.append(f"{s} {r}")
        if self.shortness:
            parts.append(f"short {self.shortness}")
        if self.doubletons:
            parts.append(f"doubletons {self.doubletons}")
        if self.aces:
            parts.append(f"aces {self.aces}")
        if self.kings:
            parts.append(f"kings {self.kings}")
        parts += [f"top {s} {r}" for s, r in self.top]
        parts += [f"ak {s} {r}" for s, r in self.ak]
        parts += [f"side-ak({t}) {r}" for t, r in self.side_ak]
        parts += [str(lg) for lg in self.longer]
        parts += [f'"{n}"' for n in self.notes]
        return ", ".join(parts) if parts else "any"


class _Empty(Enum):
    """The intersection of two ranges that share no value."""

    EMPTY = auto()


_EMPTY: Final = _Empty.EMPTY


def _isect(a: Range | None, b: Range | None) -> Range | Literal[_Empty.EMPTY] | None:
    if a is None:
        return b
    if b is None:
        return a
    r = a.intersect(b)
    return _EMPTY if r is None else r


def _trump_limits(trump: str, rng: Range) -> TrumpLimits:
    return TrumpLimits(trump=trump, **rng.to_json())


def _merge_by_suit(
    a: tuple[tuple[str, Range], ...], b: tuple[tuple[str, Range], ...]
) -> tuple[tuple[str, Range], ...] | None:
    """Per-suit ranges ANDed: the same suit intersects, different suits sit side
    by side. None if a suit's ranges do not meet."""
    out = dict(a)
    for suit, rng in b:
        if suit in out:
            merged = out[suit].intersect(rng)
            if merged is None:
                return None
            out[suit] = merged
        else:
            out[suit] = rng
    return tuple((s, out[s]) for s in SUITS if s in out)


def _dedup(items: tuple) -> tuple:
    seen: list = []
    for it in items:
        if it not in seen:
            seen.append(it)
    return tuple(seen)


# --- Constraints (DNF) ----------------------------------------------------

ANY_TERM = Term()


@dataclass(frozen=True, slots=True)
class Constraint:
    """A disjunction of terms. Empty `terms` means unsatisfiable."""

    terms: tuple[Term, ...] = (ANY_TERM,)
    _mask: int | None = field(default=None, compare=False, repr=False)
    #: A catch-all made at a refined position: its hands over that position's
    #: `Local` universe, which its terms ("any") cannot say. Valid only there.
    _fine: int | None = field(default=None, compare=False, repr=False)

    # -- construction --

    @staticmethod
    def any() -> Constraint:
        return Constraint((ANY_TERM,))

    @staticmethod
    def never() -> Constraint:
        return Constraint(())

    @staticmethod
    def of(term: Term) -> Constraint:
        return Constraint((term,))

    @staticmethod
    def catchall(mask: int, fine: int | None = None) -> Constraint:
        """The hands no sibling claims.

        Carries the computed mask so proofs are exact, but exports as `{}`. A
        consumer picks the highest-priority match, so an empty rule at the
        lowest priority is reached only when nothing else matched. Writing out
        the symbolic complement instead would produce an unreadable `when`.
        `fine` is the same hands over the position's refined universe, at a
        position proved there; `mask` is then their projection.
        """
        return Constraint((ANY_TERM,), mask, fine)

    def is_any(self) -> bool:
        return self.terms == (ANY_TERM,)

    def is_never(self) -> bool:
        return not self.terms

    # -- algebra --

    def conjoin(self, other: Constraint) -> Constraint:
        """AND: cross product of terms, dropping unsatisfiable pairs."""
        if self.is_any():
            return other
        if other.is_any():
            return self
        out: list[Term] = []
        for a in self.terms:
            for b in other.terms:
                t = a.conjoin(b)
                if t is not None and t not in out:
                    out.append(t)
        return Constraint(tuple(out))

    def disjoin(self, other: Constraint) -> Constraint:
        """OR: concatenate terms."""
        return Constraint(_dedup(self.terms + other.terms))

    # -- proof face --

    def has_honours(self) -> bool:
        """Does any term say which suit an honour is in?"""
        return any(t.has_honours() for t in self.terms)

    def mask(self) -> int:
        """Bitset over the hand universe: the union of the term masks. Exact,
        except that where an honour is (`top`, `ak`, `side-ak`) is ignored: such
        a term holds every class some hand of which could satisfy it, and more.
        Exact masks for those are over a position's `Local` (`local_mask`)."""
        if self._mask is not None:
            return self._mask
        bits = 0
        for t in self.terms:
            bits |= _term_mask(t.coarse())
        object.__setattr__(self, "_mask", bits)
        return bits

    def local_mask(self, local: Local) -> int:
        """Exact bitset over a position's refined universe."""
        if self._fine is not None:
            return self._fine
        bits = 0
        for t in self.terms:
            key = ("term", t)
            m = local._cache.get(key)
            if m is None:
                m = local.lift(_term_mask(t.coarse()))
                for suit, rng in t.top:
                    m &= local.top(suit, rng.min, rng.max)
                for suit, rng in t.ak:
                    m &= local.ak(suit, rng.min, rng.max)
                for trump, rng in t.side_ak:
                    m &= local.side_ak(trump, rng.min, rng.max)
                local._cache[key] = m
            bits |= m
        return bits

    def satisfiable(self) -> bool:
        return self.mask() != 0

    def min_hcp(self) -> int:
        """The strongest HCP floor true of every term, or 0 if any term is open.

        Used to bound what partner can still hold: the deck has 40 HCP, so a
        seat facing a 15+ opening cannot itself hold more than 25. Without this
        the compiler demands rules for hands that cannot be dealt.
        """
        if not self.terms:
            return 0
        floors = [t.hcp.min if t.hcp and t.hcp.min is not None else 0 for t in self.terms]
        return min(floors)

    # -- export --

    def to_json(self) -> When:
        """Emit as `when`, factored: what every case shares at the top level,
        then one `anyOf` per independent choice. 1D's "13-21, or 11-12 with the
        Rule of 20" and its "four diamonds, or three with short clubs" are two
        choices, so they export as two `anyOf`s under `allOf` beside the major
        limits both share — not as the four cases they multiply out to. See
        `_factored`."""
        if not self.terms:
            # Unsatisfiable. Should never reach emission; the compiler errors
            # first. Encoded as an impossible range rather than silently `{}`,
            # which would match every hand.
            return {"hcp": {"min": 99}, "notes": ["unsatisfiable"]}
        return _factored([_atoms(t) for t in self.terms])

    def __str__(self) -> str:
        if not self.terms:
            return "never"
        return " | ".join(str(t) for t in self.terms)


# --- Masks ----------------------------------------------------------------
# A term's mask is the intersection of its atoms' masks, and each atom's mask is
# computed once over the universe and cached. That makes `Term.holds` the
# definition and these the fast path: same set, no per-hand loop per constraint.


def _range_mask(metric: str, rng: Range, arg: str = "") -> int:
    return metric_mask(metric, rng.min, rng.max, arg)


@cache
def _longer_mask(lg: Longer) -> int:
    a, b = metric_bytes("len", lg.longer), metric_bytes("len", lg.shorter)
    flags = bytes(
        49 if (x >= y if lg.or_equal else x > y) else 48 for x, y in zip(a, b, strict=True)
    )
    return mask_where(flags)


@cache
def _term_mask(t: Term) -> int:
    bits = full_mask()
    for m in Metric:
        if (rng := t.range(m)) is not None:
            bits &= _range_mask(m, rng)
    # Of the suited metrics, only length and support points are facts of a
    # coarse class: `top`, `ak` and `side_ak` need the refined universe.
    for m in (SuitMetric.LENGTH, SuitMetric.SUPPORT_POINTS):
        for suit, rng in t.suited(m):
            bits &= _range_mask(m, rng, suit)
    for lg in t.longer:
        bits &= _longer_mask(lg)
    # `notes` are transparent, exactly as in `Term.holds`.
    return bits


# --- Factoring for export ---------------------------------------------------
# A constraint is kept as a disjunction of terms, which multiplies independent
# choices out: two two-way choices are four terms. For export it is factored
# back. Each term becomes a set of atoms — one bound on one quantity — and the
# atoms every term shares are hoisted; then the quantities left are split into
# groups that vary independently, so the terms are exactly every combination of
# one case from each group. Each group with more than one case is an `anyOf`.

#: An atom: (quantity, bound). A quantity is a metric, with its suit if it has
#: one: ("hcp",), ("len", "D"), ("sp", "H"), ("longer", Longer(...)), ...
Atom = tuple[tuple, object]


def _atoms(t: Term) -> frozenset[Atom]:
    out: list[Atom] = [((m,), rng) for m in Metric if (rng := t.range(m)) is not None]
    out += [((m, suit), rng) for m in SuitMetric for suit, rng in t.suited(m)]
    out += [(("longer", lg), True) for lg in t.longer]
    out += [(("note", n), True) for n in t.notes]
    return frozenset(out)


def _term(atoms: frozenset[Atom] | set[Atom]) -> Term:
    """The term holding exactly these atoms."""
    ranges: dict[Metric, Range] = {}
    per_suit: dict[SuitMetric, dict[str, Range]] = {}
    longer: list[Longer] = []
    notes: list[str] = []
    for quantity, bound in atoms:
        kind = quantity[0]
        if kind == "longer":
            longer.append(quantity[1])
        elif kind == "note":
            notes.append(quantity[1])
        else:
            assert isinstance(bound, Range)
            if kind in Metric:
                ranges[Metric(kind)] = bound
            else:
                per_suit.setdefault(SuitMetric(kind), {})[quantity[1]] = bound
    suited = {
        m: tuple((s, by_suit[s]) for s in SUITS if s in by_suit) for m, by_suit in per_suit.items()
    }
    longer.sort(key=str)
    return Term.of(ranges, suited, tuple(longer), tuple(sorted(notes)))


def _project(term: frozenset[Atom], keys: frozenset[tuple]) -> frozenset[Atom]:
    return frozenset(a for a in term if a[0] in keys)


def _is_product(terms: set[frozenset[Atom]], groups: list[frozenset[tuple]]) -> bool:
    """Are the terms exactly every combination of their projections on the groups?"""
    count = 1
    for g in groups:
        count *= len({_project(t, g) for t in terms})
    return count == len(terms)


def _groups(terms: set[frozenset[Atom]]) -> list[frozenset[tuple]]:
    """The quantities split into groups that vary independently, finest first.

    Two quantities are put together when the terms tie them — when their pairs
    of bounds are not every combination of each one's bounds. The result is
    then checked as a whole; if the pairwise view was too fine, everything is
    one group, which is always correct."""
    keys = sorted({a[0] for t in terms for a in t}, key=repr)
    parent = {k: k for k in keys}

    def find(k: tuple) -> tuple:
        while parent[k] != k:
            k = parent[k]
        return k

    for i, a in enumerate(keys):
        for b in keys[i + 1 :]:
            if find(a) == find(b):
                continue
            pa, pb, pab = frozenset([a]), frozenset([b]), frozenset([a, b])
            if not _is_product({_project(t, pab) for t in terms}, [pa, pb]):
                parent[find(b)] = find(a)
    by_root: dict[tuple, set[tuple]] = {}
    for k in keys:
        by_root.setdefault(find(k), set()).add(k)
    groups = [frozenset(g) for g in by_root.values()]
    return groups if _is_product(terms, groups) else [frozenset(keys)]


def _within(narrow: frozenset[Atom], broad: frozenset[Atom]) -> bool:
    """Is every hand `narrow` admits also admitted by `broad`? True when each of
    `broad`'s bounds is one `narrow` meets at least as tightly."""
    mine = dict(narrow)
    for quantity, bound in broad:
        held = mine.get(quantity)
        if held is None:
            return False
        if isinstance(bound, Range):
            if not isinstance(held, Range):
                return False
            lo_ok = bound.min is None or (held.min is not None and held.min >= bound.min)
            hi_ok = bound.max is None or (held.max is not None and held.max <= bound.max)
            if not (lo_ok and hi_ok):
                return False
        elif held != bound:
            return False
    return True


def _drop_covered(terms: list[frozenset[Atom]]) -> list[frozenset[Atom]]:
    """The terms less any a broader one already admits: `hcp 8-10, H 4` beside
    `hcp 8-10, H 4+` says nothing. The hands admitted are unchanged."""
    kept: list[frozenset[Atom]] = []
    for i, t in enumerate(terms):
        covered = any(
            j != i and _within(t, u) and (not _within(u, t) or j < i) for j, u in enumerate(terms)
        )
        if not covered:
            kept.append(t)
    return kept


def _factored(terms: list[frozenset[Atom]]) -> When:
    """`when` for a disjunction of terms, each a set of atoms."""
    terms = _drop_covered(list(dict.fromkeys(terms)))
    distinct = set(terms)
    shared = frozenset.intersection(*distinct)
    # In the order the rule states its cases, for reading.
    rest = list(dict.fromkeys(t - shared for t in terms))
    out = _term(shared).to_json()
    choices: list[list[When]] = []
    for g in _groups(set(rest)) if len(rest) > 1 else []:
        cases = list(dict.fromkeys(_project(t, g) for t in rest))
        choices.append([_term(c).to_json() for c in cases])
    if len(choices) == 1:
        out["anyOf"] = choices[0]
    elif choices:
        out["allOf"] = [{"anyOf": cases} for cases in choices]
    return out


# --- Convenience builders used by the parser ------------------------------


def hcp(lo: int | None = None, hi: int | None = None) -> Constraint:
    return Constraint.of(Term(hcp=Range(lo, hi)))


def length(suit: str, lo: int | None = None, hi: int | None = None) -> Constraint:
    return Constraint.of(Term(length=((suit, Range(lo, hi)),)))


def note(text: str) -> Constraint:
    return Constraint.of(Term(notes=(text,)))
