"""Turning a constraint's terms back into a readable `when`.

A constraint multiplies its choices out: `(hcp 13-21 | hcp 11-12, r20 20+),
(D 4+ | D 3, C<=2)` is four terms. Written as four cases, the export would
repeat everything they share. So `factored` puts what every term has in common
at the top level, splits the rest into choices that vary independently, and
writes each choice as an `anyOf`: two here, under `allOf`. A case a broader case
covers is left out. The hands admitted are exactly the same.
"""

from __future__ import annotations

from collections.abc import Sequence

from bidc.core.hands.metrics import Metric
from bridgetypes.when import When

from .bound import Bound
from .longer import Longer
from .note import Note
from .range import Range
from .term import Term

#: What an atom bounds: a metric, a suit comparison, or a note.
_Quantity = Metric | Longer | Note
#: An atom: a quantity and its bound. A comparison or a note has no range: its
#: bound is `True`.
_Atom = tuple[_Quantity, Range | bool]


def _atoms(t: Term) -> frozenset[_Atom]:
    out: list[_Atom] = [(b.metric, b.range) for b in t.bounds]
    out += [(lg, True) for lg in t.longer]
    out += [(n, True) for n in t.notes]
    return frozenset(out)


def _term(atoms: frozenset[_Atom] | set[_Atom]) -> Term:
    """The term holding exactly these atoms."""
    bounds: list[Bound] = []
    longer: list[Longer] = []
    notes: list[Note] = []
    for quantity, bound in atoms:
        match quantity:
            case Longer():
                longer.append(quantity)
            case Note():
                notes.append(quantity)
            case Metric():
                assert isinstance(bound, Range)
                bounds.append(Bound(quantity, bound))
    longer.sort(key=str)
    return Term(tuple(bounds), tuple(longer), tuple(sorted(notes)))


def _order(q: _Quantity) -> tuple[str, ...]:
    """A fixed order of quantities, by name, so factoring is deterministic."""
    match q:
        case Metric():
            return (q.key, q.suit or "")
        case Longer():
            return ("longer", q.longer, q.shorter, "=" if q.or_equal else "")
        case Note():
            return ("note", q.text)


def _project(term: frozenset[_Atom], keys: frozenset[_Quantity]) -> frozenset[_Atom]:
    return frozenset(a for a in term if a[0] in keys)


def _is_product(terms: set[frozenset[_Atom]], groups: list[frozenset[_Quantity]]) -> bool:
    """Are the terms exactly every combination of their projections on the groups?"""
    count = 1
    for g in groups:
        count *= len({_project(t, g) for t in terms})
    return count == len(terms)


def _groups(terms: set[frozenset[_Atom]]) -> list[frozenset[_Quantity]]:
    """The quantities split into groups that vary independently, finest first.

    Two quantities are put together when the terms tie them — when their pairs
    of bounds are not every combination of each one's bounds. The result is
    then checked as a whole; if the pairwise view was too fine, everything is
    one group, which is always correct."""
    keys = sorted({a[0] for t in terms for a in t}, key=_order)
    parent = {k: k for k in keys}

    def find(k: _Quantity) -> _Quantity:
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
    by_root: dict[_Quantity, set[_Quantity]] = {}
    for k in keys:
        by_root.setdefault(find(k), set()).add(k)
    groups = [frozenset(g) for g in by_root.values()]
    return groups if _is_product(terms, groups) else [frozenset(keys)]


def _within(narrow: frozenset[_Atom], broad: frozenset[_Atom]) -> bool:
    """Is every hand `narrow` admits also admitted by `broad`? True when each of
    `broad`'s bounds is one `narrow` meets at least as tightly."""
    mine = dict(narrow)
    for quantity, bound in broad:
        if quantity not in mine:
            return False
        # A metric's bound is a range; a comparison's or a note's is `True`.
        held = mine[quantity]
        if isinstance(bound, Range):
            assert isinstance(held, Range)
            lo_ok = bound.min is None or (held.min is not None and held.min >= bound.min)
            hi_ok = bound.max is None or (held.max is not None and held.max <= bound.max)
            if not (lo_ok and hi_ok):
                return False
    return True


def _drop_covered(terms: list[frozenset[_Atom]]) -> list[frozenset[_Atom]]:
    """The terms less any a broader one already admits: `hcp 8-10, H 4` beside
    `hcp 8-10, H 4+` says nothing. The hands admitted are unchanged."""
    kept: list[frozenset[_Atom]] = []
    for i, t in enumerate(terms):
        covered = any(
            j != i and _within(t, u) and (not _within(u, t) or j < i) for j, u in enumerate(terms)
        )
        if not covered:
            kept.append(t)
    return kept


def factored(disjunction: Sequence[Term]) -> When:
    """`when` for a disjunction of terms."""
    terms = _drop_covered(list(dict.fromkeys(_atoms(t) for t in disjunction)))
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
        out.update(When(anyOf=choices[0]))
    elif choices:
        out.update(When(allOf=[When(anyOf=cases) for cases in choices]))
    return out
