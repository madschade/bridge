"""Hand constraints: symbolic for export, bitsets for proof.

A constraint has two faces and the compiler relies on both agreeing:

  * **Symbolic** — a disjunctive normal form (a list of `Term`s, each a
    conjunction of atoms), written out by `to_json` as a row's `when`.

  * **Bitset** — an exact mask over the 21,280 hand classes: the union of the
    term masks, each the intersection of cached per-atom masks. All proof
    obligations are bitwise ops on these.

The two faces are derived from one source, so a rule cannot say one thing to
the author and another to a consumer. `notes` record what the model cannot
check (honour placement): they contribute nothing to the mask and are carried
through to `when` as text.
"""

from __future__ import annotations

from dataclasses import dataclass, field, replace
from functools import cache

from .hands import SUITS, HandClass, full_mask, universe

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

    def to_json(self) -> dict[str, int]:
        out: dict[str, int] = {}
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

    def __str__(self) -> str:
        return f"{self.longer}{'>=' if self.or_equal else '>'}{self.shorter}"


# --- Terms ----------------------------------------------------------------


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
    longer: tuple[Longer, ...] = ()
    notes: tuple[str, ...] = ()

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
        # `notes` contribute nothing: they describe what this model cannot check.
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

        return Term(
            hcp=hcp,
            total_points=tp,
            support_points=tuple((t, sps[t]) for t in SUITS if t in sps),
            rule_of_20=r20,
            length=tuple((s, lens[s]) for s in SUITS if s in lens),
            shortness=short,
            doubletons=dbl,
            longer=_dedup(self.longer + other.longer),
            notes=_dedup(self.notes + other.notes),
        )

    # -- export --

    def to_json(self) -> dict:
        out: dict = {}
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
            out["supportPoints"] = {"trump": trump, **rng.to_json()}
        if self.rule_of_20:
            out["ruleOf20"] = self.rule_of_20.to_json()
        if self.length:
            out["length"] = {s: r.to_json() for s, r in self.length}
        if self.shortness:
            out["shortness"] = self.shortness.to_json()
        if self.doubletons:
            out["doubletons"] = self.doubletons.to_json()
        if self.longer:
            out["longer"] = [
                {"longer": lg.longer, "shorter": lg.shorter}
                | ({"orEqual": True} if lg.or_equal else {})
                for lg in self.longer
            ]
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
        parts += [str(lg) for lg in self.longer]
        parts += [f'"{n}"' for n in self.notes]
        return ", ".join(parts) if parts else "any"


_EMPTY = object()


def _isect(a: Range | None, b: Range | None):
    if a is None:
        return b
    if b is None:
        return a
    r = a.intersect(b)
    return _EMPTY if r is None else r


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
    def catchall(mask: int) -> Constraint:
        """The hands no sibling claims.

        Carries the computed mask so proofs are exact, but exports as `{}`. A
        consumer picks the highest-priority match, so an empty rule at the
        lowest priority is reached only when nothing else matched. Writing out
        the symbolic complement instead would produce an unreadable `when`.
        """
        return Constraint((ANY_TERM,), mask)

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

    def mask(self) -> int:
        """Exact bitset over the hand universe: the union of the term masks."""
        if self._mask is not None:
            return self._mask
        bits = 0
        for t in self.terms:
            bits |= _term_mask(t)
        object.__setattr__(self, "_mask", bits)
        return bits

    def certain_mask(self) -> int:
        """The hands this constraint certainly admits.

        `mask` is exact for a term without notes. A note narrows its term in a
        way the model cannot see — "one ace" — so such a term's mask holds hands
        it does not really admit, and is left out here.
        """
        if not any(t.notes for t in self.terms):
            return self.mask()
        bits = 0
        for t in self.terms:
            if not t.notes:
                bits |= _term_mask(t)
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

    def to_json(self) -> dict:
        """Emit as `when`.

        One term exports flat. Several export as `anyOf`, with atoms common to
        every term hoisted to the top level — top-level keys are ANDed with the
        `anyOf`, so hoisting is sound and keeps the emitted rule readable.
        """
        if not self.terms:
            # Unsatisfiable. Should never reach emission; the compiler errors
            # first. Encoded as an impossible range rather than silently `{}`,
            # which would match every hand.
            return {"hcp": {"min": 99}, "notes": ["unsatisfiable"]}
        if len(self.terms) == 1:
            return self.terms[0].to_json()

        common, rest = _factor(self.terms)
        out = common.to_json() if common != ANY_TERM else {}
        out["anyOf"] = [t.to_json() for t in rest]
        return out

    def __str__(self) -> str:
        if not self.terms:
            return "never"
        return " | ".join(str(t) for t in self.terms)


# --- Masks ----------------------------------------------------------------
# A term's mask is the intersection of its atoms' masks, and each atom's mask is
# computed once over the universe and cached. That makes `Term.holds` the
# definition and these the fast path: same set, no per-hand loop per constraint.


@cache
def _buckets(metric: str, arg: str = "") -> dict[int, int]:
    """Classes grouped by one metric's value: value -> bitset."""
    get = {
        "hcp": lambda hc: hc.hcp,
        "tp": HandClass.total_points,
        "r20": HandClass.rule_of_20,
        "short": lambda hc: hc.shortest,
        "dbl": lambda hc: hc.doubletons,
        "len": lambda hc: hc.length(arg),
        "sp": lambda hc: hc.support_points(arg),
    }[metric]
    out: dict[int, int] = {}
    for i, hc in enumerate(universe()):
        v = get(hc)
        out[v] = out.get(v, 0) | (1 << i)
    return out


@cache
def _range_mask(metric: str, rng: Range, arg: str = "") -> int:
    bits = 0
    for v, m in _buckets(metric, arg).items():
        if rng.contains(v):
            bits |= m
    return bits


@cache
def _longer_mask(lg: Longer) -> int:
    bits = 0
    for i, hc in enumerate(universe()):
        if lg.holds(hc):
            bits |= 1 << i
    return bits


@cache
def _term_mask(t: Term) -> int:
    bits = full_mask()
    if t.hcp:
        bits &= _range_mask("hcp", t.hcp)
    if t.total_points:
        bits &= _range_mask("tp", t.total_points)
    for trump, rng in t.support_points:
        bits &= _range_mask("sp", rng, trump)
    if t.rule_of_20:
        bits &= _range_mask("r20", t.rule_of_20)
    for suit, rng in t.length:
        bits &= _range_mask("len", rng, suit)
    if t.shortness:
        bits &= _range_mask("short", t.shortness)
    if t.doubletons:
        bits &= _range_mask("dbl", t.doubletons)
    for lg in t.longer:
        bits &= _longer_mask(lg)
    # `notes` are transparent, exactly as in `Term.holds`.
    return bits


def _factor(terms: tuple[Term, ...]) -> tuple[Term, list[Term]]:
    """Hoist atoms shared by every term into a common prefix term."""
    first = terms[0]
    common = Term()
    strip: dict[str, object] = {}

    def shared(get) -> bool:
        v = get(first)
        return v not in (
            None,
            (),
        ) and all(get(t) == v for t in terms)

    if shared(lambda t: t.hcp):
        common = replace(common, hcp=first.hcp)
        strip["hcp"] = None
    if shared(lambda t: t.shortness):
        common = replace(common, shortness=first.shortness)
        strip["shortness"] = None
    if shared(lambda t: t.rule_of_20):
        common = replace(common, rule_of_20=first.rule_of_20)
        strip["rule_of_20"] = None
    if shared(lambda t: t.length):
        common = replace(common, length=first.length)
        strip["length"] = ()
    if shared(lambda t: t.longer):
        common = replace(common, longer=first.longer)
        strip["longer"] = ()

    rest = [replace(t, **strip) for t in terms] if strip else list(terms)
    return common, rest


# --- Convenience builders used by the parser ------------------------------


def hcp(lo: int | None = None, hi: int | None = None) -> Constraint:
    return Constraint.of(Term(hcp=Range(lo, hi)))


def length(suit: str, lo: int | None = None, hi: int | None = None) -> Constraint:
    return Constraint.of(Term(length=((suit, Range(lo, hi)),)))


def note(text: str) -> Constraint:
    return Constraint.of(Term(notes=(text,)))
