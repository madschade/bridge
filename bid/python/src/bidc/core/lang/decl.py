"""Parsing a system's declarations into a `Program`: `system`, `def`, `const`,
`block`, `ladder`, `open`, `on`, `replace`, `remove` and `extend`, and the call
rules inside them.

Each file's lines arrive as `Node` trees (`lines.py`). A call rule is its call,
then its constraint, then attributes, inline or on the lines beneath it:

    1NT  hcp 15-17, balanced   priority 2
      shows 15-17 HCP; balanced
"""

from __future__ import annotations

import re
from collections.abc import Callable
from dataclasses import dataclass, field

from .attributes import ATTRIBUTES, BY_WORD, SYSTEM_FIELDS
from .call_rule import CallRule, Use
from .errors import Loc
from .invocation import parse_invocation, parse_signature
from .lines import Node
from .program import Const, Def, Program
from .rule_set import RuleSet, RuleSetKind


def _flatten(nodes: list[Node]) -> list[Node]:
    """Depth-first flatten, for declarations whose body is plain text."""
    out: list[Node] = []
    for n in nodes:
        out.append(n)
        out += _flatten(n.children)
    return out


def parse_call_rule(node: Node, program: Program) -> CallRule:
    """Parse a call line and the attributes indented beneath it.

    The head of the line is the call pattern. What follows is the constraint, up
    to the first inline attribute keyword. A trailing `@name` tags the call with
    a convention and is taken off first, so it cannot be mistaken for the value
    of whatever attribute precedes it.
    """
    pattern, _, tail = node.text.partition(" ")
    tail = tail.strip()

    # `@convention` is stripped before anything else splits the line.
    convention = ""
    words = tail.split()
    if words and words[-1].startswith("@"):
        convention = words[-1][1:]
        tail = " ".join(words[:-1]).strip()

    constraint, inline = _split_inline(tail)
    constraint = constraint.rstrip(",").strip()

    rule = CallRule(pattern=pattern, when=constraint, loc=node.loc, convention=convention)
    for kw, value in inline:
        _apply(rule, kw, value, node)
    for child in node.children:
        # A child line may carry several attributes, exactly as an inline tail
        # can: `priority 2   if C != H`. Re-split it rather than handing the
        # whole remainder to the first keyword, which would read a `priority`
        # of "2   if C != H".
        leading, attrs = _split_inline(child.text)
        if not attrs:
            _apply(rule, child.head, child.rest, child)
            continue
        if leading.strip():
            raise child.error(
                f"unexpected {leading.strip()!r} before {attrs[0][0]!r}",
                "an attribute line starts with the attribute name",
            )
        for kw, value in attrs:
            _apply(rule, kw, value, child)
    return rule


def _split_inline(text: str) -> tuple[str, list[tuple[str, str]]]:
    """Split `<constraint> [kw value]...` into the constraint and the attributes."""
    pairs: list[tuple[str, str]] = []
    cut, kw = _next_keyword(text)
    if kw is None:
        return text, pairs
    constraint, buf = text[:cut].strip(), text[cut + len(kw) + 1 :]

    while True:
        if BY_WORD[kw].prose:
            pairs.append((kw, buf.strip()))
            return constraint, pairs
        cut, nxt = _next_keyword(buf)
        if nxt is None:
            pairs.append((kw, buf.strip()))
            return constraint, pairs
        pairs.append((kw, buf[:cut].strip()))
        kw, buf = nxt, buf[cut + len(nxt) + 1 :]


def _next_keyword(text: str) -> tuple[int, str | None]:
    """Index and name of the earliest inline keyword in `text`.

    Matched against a space-padded copy so a keyword at the very start of the
    remainder is found too — `pass   priority -1` leaves `priority -1` with no
    leading space, and missing it silently folds the attribute into the
    constraint.
    """
    # Padded both sides so a keyword at the very start or the very end is found:
    # `priority -1  else` has no space after `else`.
    padded = " " + text + " "
    best: tuple[int, str] | None = None
    for k in BY_WORD:
        i = padded.find(f" {k} ")
        if i >= 0 and (best is None or i < best[0]):
            best = (i, k)
    # padded[i] is the space before the keyword, so in `text` it starts at i.
    return (best[0], best[1]) if best else (-1, None)


def _apply(rule: CallRule, word: str, value: str, node: Node) -> None:
    attribute = BY_WORD.get(word)
    if attribute is None:
        raise node.error(
            f"unknown attribute {word!r}",
            f"attributes: {' '.join(a.word for a in ATTRIBUTES)}",
        )
    attribute.set(rule, value, node.loc)


@dataclass(slots=True)
class RuleBody:
    """What the lines of a rule set say: its rules, and the settings among them."""

    rules: list[CallRule | Use] = field(default_factory=list)
    cover: bool = False
    fallback: bool = False
    partial: bool = False
    domain: str = ""
    trump: str = ""


def parse_rule_body(nodes: list[Node], program: Program) -> RuleBody:
    """The body of a block, a ladder, the openings or an `on` set."""
    body = RuleBody()
    for n in nodes:
        match n.head:
            case "cover":
                body.cover = True
            case "fallback":
                body.fallback = True
            case "partial":
                body.partial = True
            case "domain":
                body.domain = n.rest
            case "trump":
                body.trump = n.rest
            case "use" if not n.children:
                body.rules.append(Use(parse_invocation(n.rest, n.loc), n.loc))
            case _:
                body.rules.append(parse_call_rule(n, program))
    return body


def parse_program(forests: list[list[Node]], base: Program | None = None) -> Program:
    """Every declaration, then every `replace` and `remove`, then every
    `extend`, so each finds what it changes whichever file declares it.

    With a `base` (the program of the system this one extends), the
    declarations are read on top of it: `replace`, `remove` and `extend` change
    what the base declares too, and may change what the base itself replaced.
    """
    program = base if base is not None else Program()
    replacements: list[Node] = []
    extensions: list[Node] = []
    for nodes in forests:
        for node in nodes:
            match node.head:
                case "replace" | "remove":
                    replacements.append(node)
                case "extend":
                    extensions.append(node)
                case _:
                    _parse_decl(node, program)
    changed: dict[tuple[str, str], Loc] = {}
    for node in replacements:
        if node.head == "remove":
            _parse_remove(node, program, changed)
        else:
            _parse_replace(node, program, changed)
    for node in extensions:
        _parse_extend(node, program)
    return program


def _guard_key(guard: str) -> str:
    return ", ".join(c.strip() for c in guard.split(","))


def _parse_replace(node: Node, program: Program, replaced: dict[tuple[str, str], Loc]) -> None:
    """`replace <declaration>`: swap an imported declaration for this one, in
    its place. What it replaces must exist, so a renamed module cannot leave a
    replacement that silently overrides nothing."""
    inner = Node(text=node.rest, loc=node.loc, indent=node.indent, children=node.children)
    kind, rest = inner.head, inner.rest
    match kind:
        case "def":
            name = rest.partition(" ")[0]
            exists = name in program.defs
        case "const":
            name = rest.partition(" ")[0]
            exists = name in program.consts
        case "ladder" | "block":
            name = parse_signature(rest, node.loc)[0] if rest else ""
            exists = name in program.blocks and program.blocks[name].kind == kind
        case "on":
            name = _guard_key(rest)
            exists = any(_guard_key(s.guard) == name for s in program.situations)
        case "open":
            name = ""
            exists = program.root is not None
        case _:
            raise node.error(
                f"cannot replace {kind or 'nothing'!r}",
                "replace def <name>, const <name>, ladder <name>, block <name>, on <guard>, or open",
            )
    target = f"{kind} {name}".strip()
    if not exists:
        raise node.error(f"`replace {target}`: there is no {target} to replace")
    if (kind, name) in replaced:
        raise node.error(f"{target} is already replaced or removed at {replaced[kind, name]}")
    replaced[kind, name] = node.loc

    match kind:
        case "def":
            del program.defs[name]
            _parse_decl(inner, program)
        case "const":
            del program.consts[name]
            _parse_decl(inner, program)
        case "ladder" | "block":
            del program.blocks[name]
            _parse_decl(inner, program)
        case "on":
            # Rebuilt in the same slot, so the order situations are read in
            # does not change.
            i = next(i for i, s in enumerate(program.situations) if _guard_key(s.guard) == name)
            del program.situations[i]
            _parse_decl(inner, program)
            program.situations.insert(i, program.situations.pop())
        case "open":
            program.root = None
            _parse_decl(inner, program)


def _parse_remove(node: Node, program: Program, changed: dict[tuple[str, str], Loc]) -> None:
    """`remove on <guard>`: drop a situation declared elsewhere, so the
    positions it described fall to whatever else matches them. What it removes
    must exist, as with `replace`, and nothing else may replace it."""
    inner = Node(text=node.rest, loc=node.loc, indent=node.indent, children=node.children)
    if inner.head != "on":
        raise node.error(
            f"cannot remove {inner.head or 'nothing'!r}",
            "remove on <guard>; to change a def, const, ladder, block or open, replace it",
        )
    if node.children:
        raise node.error("`remove` takes no body", "to change the situation, replace it")
    key = _guard_key(inner.rest)
    i = next((i for i, s in enumerate(program.situations) if _guard_key(s.guard) == key), None)
    if i is None:
        raise node.error(f"`remove on {key}`: there is no on {key} to remove")
    if ("on", key) in changed:
        raise node.error(f"on {key} is already replaced or removed at {changed['on', key]}")
    changed["on", key] = node.loc
    del program.situations[i]


def _parse_extend(node: Node, program: Program) -> None:
    """`extend on <guard>`: add rules to a situation declared elsewhere, and
    `cover`, `fallback` or `partial` to it. What it extends must exist, as with
    `replace`."""
    inner = Node(text=node.rest, loc=node.loc, indent=node.indent, children=node.children)
    if inner.head != "on":
        raise node.error(
            f"cannot extend {inner.head or 'nothing'!r}",
            "extend on <guard>; to change a def, const, ladder, block or open, replace it",
        )
    key = _guard_key(inner.rest)
    target = next((s for s in program.situations if _guard_key(s.guard) == key), None)
    if target is None:
        raise node.error(f"`extend on {key}`: there is no on {key} to extend")
    body = parse_rule_body(inner.children, program)
    if body.domain or body.trump:
        raise node.error(
            "`extend` adds rules, `cover`, `fallback` and `partial`",
            "to change a situation's domain or trump, replace it",
        )
    target.rules += body.rules
    target.cover = target.cover or body.cover
    target.fallback = target.fallback or body.fallback
    target.partial = target.partial or body.partial


def _parse_decl(node: Node, program: Program) -> None:
    declare = _DECLARATIONS.get(node.head)
    if declare is None:
        raise node.error(
            f"unknown declaration {node.head!r}",
            f"declarations: {' '.join(_DECLARATIONS)} replace remove extend",
        )
    declare(node, program)


def _import(node: Node, program: Program) -> None:
    """Read by the loader (`sources.read_sources`), which adds each module's
    declarations to the program."""


def _system(node: Node, program: Program) -> None:
    program.system_id = node.rest or program.system_id
    for c in node.children:
        f = SYSTEM_FIELDS.get(c.head)
        if f is None:
            raise c.error(f"unknown system field {c.head!r}", f"fields: {' '.join(SYSTEM_FIELDS)}")
        f.set(program, c.rest, c.loc)


def _def(node: Node, program: Program) -> None:
    name, _, body = node.rest.partition(" ")
    body = body.strip()
    if not body and node.children:
        # A long disjunction reads better broken across lines, one alternative
        # per line with a leading `|`. Join them back up.
        body = " ".join(c.text for c in _flatten(node.children))
    if not body:
        raise node.error(
            "def needs a name and a constraint",
            "e.g. def balanced  short 2+, C<=5, D<=5, H<=5, S<=5\n"
            "        or put the constraint on the following indented lines",
        )
    if name in program.defs:
        raise node.error(
            f"{name!r} is already defined at {program.defs[name].loc}",
            f"to override an imported one, write `replace def {name} ...`",
        )
    program.defs[name] = Def(body, node.loc)


_CONST_NAME = re.compile(r"[a-z][a-z0-9-]*")


def _const(node: Node, program: Program) -> None:
    """`const <name> <number>`: a number rules write as `{name}`."""
    name, _, value = node.rest.partition(" ")
    value = value.strip()
    if node.children or not _CONST_NAME.fullmatch(name) or not value.isdigit():
        raise node.error(
            "const needs a lower-case name and a whole number",
            "e.g. const game 25, then team-hcp {game}+ in a rule",
        )
    if name in program.consts:
        raise node.error(
            f"{name!r} is already defined at {program.consts[name].loc}",
            f"to override an imported one, write `replace const {name} ...`",
        )
    program.consts[name] = Const(int(value), node.loc)


def _block(node: Node, program: Program) -> None:
    """A `block`, or a `ladder`: a block with parameters, which always covers."""
    kind = RuleSetKind(node.head)
    name, params = parse_signature(node.rest, node.loc)
    body = parse_rule_body(node.children, program)
    if body.partial:
        raise node.error("`partial` is for an `on` situation")
    if name in program.blocks:
        raise node.error(
            f"{kind} {name!r} is already declared at {program.blocks[name].loc}",
            f"to override an imported one, write `replace {kind} {name}(...)`",
        )
    program.blocks[name] = RuleSet(
        name=name,
        params=params,
        rules=body.rules,
        loc=node.loc,
        kind=kind,
        cover=body.cover or kind is RuleSetKind.LADDER,
        domain=body.domain,
        trump=body.trump,
    )


def _open(node: Node, program: Program) -> None:
    """The openings. Every `open` in a system adds to the one set."""
    body = parse_rule_body(node.children, program)
    if body.partial:
        raise node.error("`partial` is for an `on` situation")
    if program.root is not None:
        program.root.rules += body.rules
        program.root.cover = program.root.cover or body.cover
        return
    program.root = RuleSet(
        name="__root__",
        params=[],
        rules=body.rules,
        loc=node.loc,
        kind=RuleSetKind.ROOT,
        cover=body.cover,
        domain=body.domain,
        trump=body.trump,
    )


def _on(node: Node, program: Program) -> None:
    guard = node.rest.strip()
    if not guard:
        raise node.error(
            "`on` needs a situation",
            "e.g. on responder, partner-opened 1-major as M, uncontested",
        )
    for other in program.situations:
        if _guard_key(other.guard) == _guard_key(guard):
            raise node.error(
                f"this situation is already described at {other.loc}",
                "to override an imported one, write `replace on ...`",
            )
    body = parse_rule_body(node.children, program)
    program.situations.append(
        RuleSet(
            name=f"on {guard}",
            params=[],
            rules=body.rules,
            loc=node.loc,
            kind=RuleSetKind.ON,
            cover=body.cover,
            fallback=body.fallback,
            partial=body.partial,
            domain=body.domain,
            trump=body.trump,
            guard=guard,
        )
    )


#: Each declaration, by the word that starts it. `replace`, `remove` and
#: `extend` wrap one of these and are read after all of them (`parse_program`).
_DECLARATIONS: dict[str, Callable[[Node, Program], None]] = {
    "system": _system,
    "import": _import,
    "def": _def,
    "const": _const,
    "block": _block,
    "ladder": _block,
    "open": _open,
    "on": _on,
}
