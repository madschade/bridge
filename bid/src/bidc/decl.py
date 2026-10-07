"""Parsing declarations and call rules.

Parameters are bound by textual substitution of `{name}` before the constraint
and call pattern are parsed.
"""

from __future__ import annotations

from dataclasses import dataclass, field

from .calls import SUIT_NAME, SUIT_SYMBOL
from .lines import Loc, Node, SourceError
from .state import Force

FORCE_WORDS = {
    "none": Force.NONE,
    "invitational": Force.INVITATIONAL,
    "invite": Force.INVITATIONAL,
    "forcing": Force.FORCING,
    "game-forcing": Force.GAME_FORCING,
    "gf": Force.GAME_FORCING,
    "signoff": Force.SIGNOFF,
    "asking": Force.ASKING,
}


@dataclass(slots=True)
class Invocation:
    """A reference to a block or ladder with bound arguments.

    Arguments may be positional or named: `weak-two(S)` and `weak-two(T=S)` are
    the same call. Positional is the readable form for a one-parameter ladder,
    named for anything wider.
    """

    name: str
    args: dict[str, str] = field(default_factory=dict)
    positional: list[str] = field(default_factory=list)
    loc: Loc | None = None

    def substitute(self, bindings: dict[str, str]) -> Invocation:
        return Invocation(
            self.name,
            {k: subst(v, bindings) for k, v in self.args.items()},
            [subst(v, bindings) for v in self.positional],
            self.loc,
        )

    def resolve(self, params: list[str], loc: Loc | None) -> dict[str, str]:
        """Bind positional arguments onto `params`, then merge the named ones."""
        if len(self.positional) > len(params):
            raise SourceError(
                loc or self.loc,
                f"{self.name!r} takes {len(params)} argument(s), "
                f"given {len(self.positional)} positionally",
            )
        out = dict(zip(params, self.positional, strict=False))
        for k, v in self.args.items():
            if k in out:
                raise SourceError(loc or self.loc, f"{self.name!r} got {k!r} twice")
            out[k] = v
        return out

    def key(self) -> tuple:
        return (self.name, tuple(self.positional), tuple(sorted(self.args.items())))

    def __str__(self) -> str:
        inner = ", ".join(self.positional + [f"{k}={v}" for k, v in self.args.items()])
        return f"{self.name}({inner})"


@dataclass(slots=True)
class CallRule:
    """One call and everything the system says about it."""

    pattern: str  # "2{M}", "1NT", "pass", "X", "XX"
    when: str  # raw constraint source, pre-substitution
    loc: Loc

    shows: list[str] = field(default_factory=list)
    denies: list[str] = field(default_factory=list)
    why: str = ""
    instruction: str = ""
    alias: str = ""  # display override, e.g. "2♣ Stayman"
    convention: str = ""
    priority: str = ""  # an int, or a `{param}` resolved at expansion

    use: list[Invocation] = field(default_factory=list)  # inline a ladder here
    guard: str = ""  # `if ...` state condition

    force: Force | None = None
    asking: str = ""
    agree: str = ""  # suit this call agrees as trump
    sets: set[str] = field(default_factory=set)
    #: Assert this rule's constraint is *exactly* the complement of its
    #: siblings. The catch-all in a rule set (usually `pass`) is where a
    #: totality proof would otherwise go vacuous, so this is the obligation
    #: that carries real weight there.
    is_else: bool = False

    def substitute(self, b: dict[str, str]) -> CallRule:
        return CallRule(
            pattern=subst(self.pattern, b),
            when=subst(self.when, b),
            loc=self.loc,
            shows=[subst(s, b) for s in self.shows],
            denies=[subst(s, b) for s in self.denies],
            why=subst(self.why, b),
            instruction=subst(self.instruction, b),
            alias=subst(self.alias, b),
            convention=subst(self.convention, b),
            priority=subst(self.priority, b),
            is_else=self.is_else,
            use=[u.substitute(b) for u in self.use],
            guard=subst(self.guard, b),
            force=self.force,
            asking=subst(self.asking, b),
            agree=subst(self.agree, b),
            sets={subst(s, b) for s in self.sets},
        )


@dataclass(slots=True)
class RuleSet:
    """A named, parameterised set of call rules."""

    name: str
    params: list[str]
    rules: list[CallRule]
    loc: Loc
    cover: bool = False
    #: An `on` set that applies only where no other situation does: a general
    #: principle, which any specific agreement outranks.
    fallback: bool = False
    domain: str = ""  # constraint restricting the hands this set claims
    trump: str = ""  # param or suit supplying the implicit trump for `sp`
    kind: str = "block"  # "block" | "ladder" | "root" | "on"
    #: For an `on` set: the situation it describes. The compiler matches this
    #: against each position's state instead of being told where to apply.
    guard: str = ""

    def bind_invocation(self, inv: Invocation) -> RuleSet:
        return self.bind(inv.resolve(self.params, self.loc))

    def bind(self, args: dict[str, str]) -> RuleSet:
        missing = [p for p in self.params if p not in args]
        if missing:
            raise SourceError(
                self.loc,
                f"{self.kind} {self.name!r} needs argument(s) {', '.join(missing)}",
            )
        extra = [k for k in args if k not in self.params]
        if extra:
            raise SourceError(
                self.loc,
                f"{self.kind} {self.name!r} has no parameter(s) {', '.join(extra)}",
            )
        return RuleSet(
            name=self.name,
            params=[],
            rules=[r.substitute(args) for r in self.rules],
            loc=self.loc,
            cover=self.cover,
            fallback=self.fallback,
            domain=subst(self.domain, args),
            trump=subst(self.trump, args),
            kind=self.kind,
            guard=self.guard,
        )

    def bind_situation(self, bindings: dict[str, str]) -> RuleSet:
        """Bind the variables a situation guard captured (`... as M`)."""
        return RuleSet(
            name=self.name,
            params=[],
            rules=[r.substitute(bindings) for r in self.rules],
            loc=self.loc,
            cover=self.cover,
            fallback=self.fallback,
            domain=subst(self.domain, bindings),
            trump=subst(self.trump, bindings),
            kind=self.kind,
            guard=self.guard,
        )


@dataclass(slots=True)
class Program:
    """Everything parsed, before expansion."""

    system_id: str = "sayc"
    system_name: str = ""
    system_summary: str = ""
    defs: dict[str, str] = field(default_factory=dict)
    def_locs: dict[str, Loc] = field(default_factory=dict)
    blocks: dict[str, RuleSet] = field(default_factory=dict)
    root: RuleSet | None = None
    #: Situation-keyed rule sets, most specific first (sorted at parse time).
    situations: list[RuleSet] = field(default_factory=list)
    max_depth: int = 24

    def lookup(self, name: str, loc: Loc | None) -> RuleSet:
        rs = self.blocks.get(name)
        if rs is None:
            near = _closest(name, self.blocks)
            raise SourceError(
                loc,
                f"no block or ladder named {name!r}",
                f"did you mean {near!r}?" if near else "declare it with `block` or `ladder`",
            )
        return rs


# --- substitution ---------------------------------------------------------


def subst(text: str, bindings: dict[str, str]) -> str:
    """Replace `{M}` with its binding, `{M:name}` with the suit's name and
    `{M:sym}` with its symbol.

    Unknown placeholders are left alone so a nested instantiation can fill them
    in later.
    """
    if not text or "{" not in text:
        return text
    out = text
    for k, v in bindings.items():
        if v in SUIT_NAME:
            out = out.replace("{" + k + ":name}", SUIT_NAME[v])
            out = out.replace("{" + k + ":sym}", SUIT_SYMBOL[v])
        out = out.replace("{" + k + "}", v)
    return out


def _flatten(nodes: list[Node]) -> list[Node]:
    """Depth-first flatten, for declarations whose body is plain text."""
    out: list[Node] = []
    for n in nodes:
        out.append(n)
        out += _flatten(n.children)
    return out


def _closest(name: str, pool) -> str | None:
    import difflib

    m = difflib.get_close_matches(name, list(pool), n=1, cutoff=0.6)
    return m[0] if m else None


# --- parsing --------------------------------------------------------------


def parse_signature(text: str, loc: Loc) -> tuple[str, list[str]]:
    """`major-raise(M, step)` -> ("major-raise", ["M", "step"])."""
    text = text.strip()
    if "(" not in text:
        return text, []
    name, _, tail = text.partition("(")
    if not tail.endswith(")"):
        raise SourceError(loc, f"missing ')' in signature {text!r}")
    params = [p.strip() for p in tail[:-1].split(",") if p.strip()]
    return name.strip(), params


def parse_invocation(text: str, loc: Loc) -> Invocation:
    """`raise-structure(M=H, step=2)` -> Invocation."""
    name, given = parse_signature(text, loc)
    args: dict[str, str] = {}
    positional: list[str] = []
    for g in given:
        if "=" in g:
            k, _, v = g.partition("=")
            args[k.strip()] = v.strip()
        elif args:
            raise SourceError(
                loc,
                f"positional argument {g!r} after a named one",
                "put positional arguments first, e.g. major-raise(H, step=2)",
            )
        else:
            positional.append(g.strip())
    return Invocation(name, args, positional, loc)


def _split_semis(text: str) -> list[str]:
    return [p.strip() for p in text.split(";") if p.strip()]


#: Attributes that may be written inline after the constraint. Order matters:
#: a *prose* attribute consumes the rest of the line, so prose goes last.
INLINE_KEYWORDS = (
    "use",
    "if",
    "alias",
    "priority",
    "forcing",
    "asking",
    "agree",
    "sets",
    "instruction",
    "else",
    "shows",
    "denies",
    "why",
)

#: Once one of these is seen inline, everything after it is its value.
INLINE_PROSE = frozenset({"shows", "denies", "why", "instruction"})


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
        _apply_attr(rule, kw, value, node)
    for child in node.children:
        # A child line may carry several attributes, exactly as an inline tail
        # can: `priority 2   if C != H`. Re-split it rather than handing the
        # whole remainder to the first keyword, which would read a `priority`
        # of "2   if C != H".
        leading, attrs = _split_inline(child.text)
        if not attrs:
            _apply_attr(rule, child.head, child.rest, child)
            continue
        if leading.strip():
            raise child.error(
                f"unexpected {leading.strip()!r} before {attrs[0][0]!r}",
                "an attribute line starts with the attribute name",
            )
        for kw, value in attrs:
            _apply_attr(rule, kw, value, child)
    return rule


def _split_inline(text: str) -> tuple[str, list[tuple[str, str]]]:
    """Split `<constraint> [kw value]...` into the constraint and the attributes."""
    pairs: list[tuple[str, str]] = []
    cut, kw = _next_keyword(text)
    if kw is None:
        return text, pairs
    constraint, buf = text[:cut].strip(), text[cut + len(kw) + 1 :]

    while True:
        if kw in INLINE_PROSE:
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
    for k in INLINE_KEYWORDS:
        i = padded.find(f" {k} ")
        if i >= 0 and (best is None or i < best[0]):
            best = (i, k)
    # padded[i] is the space before the keyword, so in `text` it starts at i.
    return (best[0], best[1]) if best else (-1, None)


def _apply_attr(rule: CallRule, kw: str, value: str, node: Node) -> None:
    match kw:
        case "shows":
            rule.shows += _split_semis(value)
        case "denies":
            rule.denies += _split_semis(value)
        case "why":
            rule.why = f"{rule.why} {value}".strip()
        case "instruction":
            rule.instruction = value
        case "alias":
            rule.alias = value
        case "use":
            rule.use.append(parse_invocation(value, node.loc))
        case "if" | "where" | "when":
            rule.guard = value
        case "priority":
            # Stored as text: a ladder may take its priority as a parameter
            # (`priority {prio}`), which is only known once arguments are bound.
            rule.priority = value.strip()
        case "forcing":
            key = (value or "forcing").strip().lower()
            if key not in FORCE_WORDS:
                raise node.error(
                    f"unknown forcing level {value!r}",
                    f"one of: {', '.join(sorted(FORCE_WORDS))}",
                )
            rule.force = FORCE_WORDS[key]
        case "asking":
            rule.asking = value
            rule.force = Force.ASKING
        case "agree":
            # Kept verbatim: upper-casing here would turn the placeholder `{m}`
            # into `{M}`, which no binding can then substitute. The suit is
            # normalised at expansion, once the value is a real suit letter.
            rule.agree = value.strip()
        case "sets":
            rule.sets |= set(value.split())
        case "else":
            rule.is_else = True
            if value.strip():
                raise node.error(
                    "`else` takes no value",
                    "write the rule's own constraint on the call line; `else` "
                    "asserts it equals the complement of its siblings",
                )
        case _:
            raise node.error(
                f"unknown attribute {kw!r}",
                "attributes: shows denies why use if alias "
                "priority forcing asking agree sets instruction else",
            )


def parse_rule_body(
    nodes: list[Node], program: Program
) -> tuple[list[CallRule], bool, str, str, bool]:
    """Shared body parser for blocks, ladders, and the root."""
    rules: list[CallRule] = []
    cover = False
    fallback = False
    domain = ""
    trump = ""
    for n in nodes:
        head = n.head
        if head == "cover":
            cover = True
        elif head == "fallback":
            fallback = True
        elif head == "domain":
            domain = n.rest
        elif head == "trump":
            trump = n.rest
        elif head == "use" and not n.children:
            # A bare `use` at set level splices a ladder's branches in place.
            rules.append(
                CallRule(
                    pattern="__use__", when="", loc=n.loc, use=[parse_invocation(n.rest, n.loc)]
                )
            )
        else:
            rules.append(parse_call_rule(n, program))
    return rules, cover, domain, trump, fallback


def parse_program(forests: list[list[Node]]) -> Program:
    """Every declaration, then every `replace`, so a replacement finds what it
    replaces whichever file declares it."""
    program = Program()
    replacements: list[Node] = []
    for nodes in forests:
        for node in nodes:
            if node.head == "replace":
                replacements.append(node)
            else:
                _parse_decl(node, program)
    replaced: dict[tuple[str, str], Loc] = {}
    for node in replacements:
        _parse_replace(node, program, replaced)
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
                "replace def <name>, ladder <name>, block <name>, on <guard>, or open",
            )
    target = f"{kind} {name}".strip()
    if not exists:
        raise node.error(f"`replace {target}`: there is no {target} to replace")
    if (kind, name) in replaced:
        raise node.error(f"{target} is already replaced at {replaced[kind, name]}")
    replaced[kind, name] = node.loc

    match kind:
        case "def":
            del program.defs[name]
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


def _parse_decl(node: Node, program: Program) -> None:
    head, rest = node.head, node.rest
    match head:
        case "import":
            # Read by the loader (`cli.read_sources`), which adds each module's
            # declarations to the program.
            pass

        case "system":
            program.system_id = rest or program.system_id
            for c in node.children:
                if c.head == "name":
                    program.system_name = c.rest
                elif c.head == "summary":
                    program.system_summary = c.rest
                elif c.head == "max-depth":
                    program.max_depth = int(c.rest)
                else:
                    raise c.error(f"unknown system field {c.head!r}")

        case "def":
            name, _, body = rest.partition(" ")
            body = body.strip()
            if not body and node.children:
                # A long disjunction reads better broken across lines, one
                # alternative per line with a leading `|`. Join them back up.
                body = " ".join(c.text for c in _flatten(node.children))
            if not body:
                raise node.error(
                    "def needs a name and a constraint",
                    "e.g. def balanced  short 2+, C<=5, D<=5, H<=5, S<=5\n"
                    "        or put the constraint on the following indented lines",
                )
            if name in program.defs:
                raise node.error(
                    f"{name!r} is already defined at {program.def_locs[name]}",
                    f"to override an imported one, write `replace def {name} ...`",
                )
            program.defs[name] = body
            program.def_locs[name] = node.loc

        case "ladder" | "block":
            name, params = parse_signature(rest, node.loc)
            rules, cover, domain, trump, fallback = parse_rule_body(node.children, program)
            if name in program.blocks:
                raise node.error(
                    f"{head} {name!r} is already declared at {program.blocks[name].loc}",
                    f"to override an imported one, write `replace {head} {name}(...)`",
                )
            program.blocks[name] = RuleSet(
                name=name,
                params=params,
                rules=rules,
                loc=node.loc,
                cover=cover or head == "ladder",
                domain=domain,
                trump=trump,
                kind=head,
            )

        case "open":
            rules, cover, domain, trump, fallback = parse_rule_body(node.children, program)
            if program.root is not None:
                program.root.rules += rules
                program.root.cover = program.root.cover or cover
                return
            program.root = RuleSet(
                name="__root__",
                params=[],
                rules=rules,
                loc=node.loc,
                cover=cover,
                domain=domain,
                trump=trump,
                kind="root",
            )

        case "on":
            if not rest.strip():
                raise node.error(
                    "`on` needs a situation",
                    "e.g. on responder, partner-opened 1-major as M, uncontested",
                )
            for other in program.situations:
                if _guard_key(other.guard) == _guard_key(rest):
                    raise node.error(
                        f"this situation is already described at {other.loc}",
                        "to override an imported one, write `replace on ...`",
                    )
            rules, cover, domain, trump, fallback = parse_rule_body(node.children, program)
            program.situations.append(
                RuleSet(
                    name=f"on {rest.strip()}",
                    params=[],
                    rules=rules,
                    loc=node.loc,
                    cover=cover,
                    fallback=fallback,
                    domain=domain,
                    trump=trump,
                    kind="on",
                    guard=rest.strip(),
                )
            )

        case _:
            raise node.error(
                f"unknown declaration {head!r}",
                "declarations: system import def ladder block on open replace",
            )
