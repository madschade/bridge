"""Agreements: what partners settle between them, and the conventions that
settle it.

An agreement is something every partnership must decide, such as what its
signals mean. It lives in `conventions/<id>/`: `00-agreement.play` names its
terms, the words a strategy may use, each a set of cards, a number or a test;
every other `.play` file there is a convention, one way of settling it, which
defines every term.

    agreement signals
      name Signals
      default standard

    # The card that asks partner to go on with the suit they led.
    term encouraging-card  cards

    convention standard
      name Standard signals

    def encouraging-card  highest legal in led below (hand honours)

A convention reads only its own `def`s, so it means the same in every
strategy. It may keep `def`s besides its terms; strategies see only the terms.
A strategy says which agreements it `plays`, and the partnership chooses the
convention for each.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from .lang import Defs, def_parts
from .lines import Loc, Node, SourceError, read_file

AGREEMENT_FILE = "00-agreement.play"

#: What a term may be, as `def` bodies are read.
TERM_KINDS = ("cards", "number", "test")

Expr = dict[str, Any]


@dataclass(slots=True)
class Convention:
    id: str
    loc: Loc
    name: str = ""
    summary: str = ""
    #: Each term, read as the convention defines it: (kind, expression).
    terms: dict[str, tuple[str, Expr]] = field(default_factory=dict)


@dataclass(slots=True)
class Agreement:
    id: str
    loc: Loc
    name: str = ""
    summary: str = ""
    #: The convention a partnership plays when it chooses none.
    default: str = ""
    #: Each term's kind.
    terms: dict[str, str] = field(default_factory=dict)
    conventions: dict[str, Convention] = field(default_factory=dict)


def discover(root: Path) -> list[str]:
    """The id of every `conventions/<id>/` holding an agreement."""
    if not root.is_dir():
        return []
    return sorted(d.name for d in root.iterdir() if (d / AGREEMENT_FILE).is_file())


def load(root: Path, aid: str) -> Agreement:
    """The agreement `aid` and every convention of it, each checked."""
    path = root / aid / AGREEMENT_FILE
    if not path.is_file():
        raise SourceError(None, f"no agreement {aid!r}", f"agreements: {', '.join(discover(root))}")
    agreement = _agreement(read_file(path, root.parent), aid)
    for f in sorted((root / aid).glob("*.play")):
        if f.name != AGREEMENT_FILE:
            c = _convention(read_file(f, root.parent), f.stem, agreement)
            agreement.conventions[c.id] = c
    if agreement.default not in agreement.conventions:
        raise SourceError(
            agreement.loc,
            f"the default {agreement.default!r} is not a convention of {aid}",
            f"conventions: {', '.join(agreement.conventions) or 'none'}",
        )
    return agreement


def _header(n: Node, keyword: str, expected: str, attributes: tuple[str, ...]) -> dict[str, str]:
    """The attributes of an `agreement` or `convention` header."""
    if n.head != keyword:
        raise n.error(f"expected `{keyword} {expected}` first")
    if n.rest != expected:
        raise n.error(f"`{keyword} {n.rest}` sits in a file for {expected!r}")
    out: dict[str, str] = {}
    for c in n.children:
        if c.head not in attributes:
            raise c.error(f"unknown attribute {c.head!r}", f"expected {', '.join(attributes)}")
        if not c.rest:
            raise c.error(f"`{c.head}` needs a value")
        out[c.head] = c.rest
    return out


def _agreement(nodes: list[Node], aid: str) -> Agreement:
    if not nodes:
        raise SourceError(None, f"{aid}/{AGREEMENT_FILE} is empty")
    attrs = _header(nodes[0], "agreement", aid, ("name", "summary", "default"))
    if "default" not in attrs:
        raise nodes[0].error("an agreement names its `default` convention")
    a = Agreement(aid, nodes[0].loc, attrs.get("name", ""), attrs.get("summary", ""))
    a.default = attrs["default"]
    for n in nodes[1:]:
        parts = n.rest.split()
        if n.head != "term" or len(parts) != 2 or parts[1] not in TERM_KINDS:
            raise n.error("expected `term <name> <kind>`", f"kinds: {', '.join(TERM_KINDS)}")
        if parts[0] in a.terms:
            raise n.error(f"term {parts[0]!r} is named twice")
        a.terms[parts[0]] = parts[1]
    return a


def _convention(nodes: list[Node], cid: str, agreement: Agreement) -> Convention:
    if not nodes:
        raise SourceError(None, f"convention {cid!r} of {agreement.id} is empty")
    attrs = _header(nodes[0], "convention", cid, ("name", "summary"))
    c = Convention(cid, nodes[0].loc, attrs.get("name", ""), attrs.get("summary", ""))
    own: dict[str, Node] = {}
    for n in nodes[1:]:
        if n.head != "def":
            raise n.error(
                f"a convention holds `def`s, not {n.head!r}",
                "rules belong to the strategies that play it",
            )
        name, _ = def_parts(n)
        if name in own:
            raise n.error(f"{name!r} is defined twice", f"first at {own[name].loc}")
        own[name] = n
    defs = Defs(own)
    for name in own:
        defs.get(name)  # every def is checked, used or not
    for term, kind in agreement.terms.items():
        if term not in own:
            raise nodes[0].error(f"{cid} does not define {term!r}, a term of {agreement.id}")
        found = defs.get(term)[0]
        if found != kind:
            raise own[term].error(
                f"{term!r} is a {kind} term of {agreement.id}, defined as {found}"
            )
        c.terms[term] = defs.get(term)
    return c
