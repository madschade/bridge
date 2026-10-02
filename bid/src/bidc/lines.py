"""Source reading: comments, indentation, and locations for diagnostics.

The surface syntax is line-oriented and indentation-structured, so the "lexer"
is just this: strip comments, group lines into a tree by indent, and keep a
`Loc` on every node so any later error can point at the exact file and line.

Continuation lines are supported for prose: a line indented deeper than its
parent *keyword* line and starting with no recognised keyword is folded into
the previous line's text. That is what lets a long `why` wrap naturally without
quoting or backslashes.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path


@dataclass(frozen=True, slots=True)
class Loc:
    file: str
    line: int

    def __str__(self) -> str:
        return f"{self.file}:{self.line}"


class SourceError(Exception):
    """A diagnostic with a source location."""

    def __init__(self, loc: Loc | None, message: str, hint: str = "") -> None:
        self.loc = loc
        self.message = message
        self.hint = hint
        super().__init__(f"{loc}: {message}" if loc else message)

    def render(self) -> str:
        head = f"{self.loc}: error: {self.message}" if self.loc else f"error: {self.message}"
        return f"{head}\n  hint: {self.hint}" if self.hint else head


@dataclass(slots=True)
class Node:
    """One logical line plus the lines indented beneath it."""

    text: str
    loc: Loc
    indent: int
    children: list[Node] = field(default_factory=list)

    @property
    def head(self) -> str:
        """First whitespace-delimited word."""
        return self.text.split(maxsplit=1)[0] if self.text else ""

    @property
    def rest(self) -> str:
        parts = self.text.split(maxsplit=1)
        return parts[1].strip() if len(parts) > 1 else ""

    def error(self, message: str, hint: str = "") -> SourceError:
        return SourceError(self.loc, message, hint)

    def __repr__(self) -> str:
        return f"Node({self.text!r}@{self.loc}, {len(self.children)} children)"


def strip_comment(line: str) -> str:
    """Remove a `#` comment, respecting double-quoted spans."""
    out: list[str] = []
    in_quote = False
    for ch in line:
        if ch == '"':
            in_quote = not in_quote
        elif ch == "#" and not in_quote:
            break
        out.append(ch)
    return "".join(out).rstrip()


#: Attributes whose value is free prose, so a deeper line that follows one may
#: be a continuation of it. This is the only place wrapping is allowed, which
#: keeps the indentation structure unambiguous everywhere else.
PROSE_KEYWORDS = frozenset({"why", "shows", "denies", "summary", "instruction", "name", "note"})

#: Every word that can begin a body line. Kept for diagnostics; the reader no
#: longer consults it to decide what is a continuation.
ATTRIBUTE_KEYWORDS = frozenset(
    {
        "shows",
        "denies",
        "why",
        "then",
        "contested",
        "use",
        "if",
        "where",
        "when",
        "alias",
        "instruction",
        "priority",
        "forcing",
        "asking",
        "agree",
        "sets",
        "cover",
        "else",
        "domain",
        "trump",
        "note",
        "name",
        "summary",
        "max-depth",
    }
)

#: Declaration keywords, which likewise never continue prose.
DECL_KEYWORDS = frozenset({"system", "def", "ladder", "block", "open", "import"})


def read_nodes(text: str, filename: str) -> list[Node]:
    """Parse source text into a forest of `Node`s keyed by indentation."""
    roots: list[Node] = []
    stack: list[Node] = []
    last: Node | None = None

    for lineno, raw in enumerate(text.splitlines(), start=1):
        stripped = strip_comment(raw)
        if not stripped.strip():
            continue
        indent = len(stripped) - len(stripped.lstrip())
        content = stripped.strip()
        loc = Loc(filename, lineno)

        # Prose continuation: deeper than a line that takes prose.
        if last is not None and indent > last.indent and _is_continuation(last, content):
            last.text = f"{last.text} {content}"
            continue

        node = Node(text=content, loc=loc, indent=indent)

        while stack and stack[-1].indent >= indent:
            stack.pop()
        if stack:
            stack[-1].children.append(node)
        else:
            roots.append(node)
        stack.append(node)
        last = node

    return roots


#: Body attributes that take no value at all, so a line consisting only of one
#: is an attribute rather than the start of prose.
BARE_KEYWORDS = frozenset({"cover", "else"})


def _is_continuation(last: Node, content: str) -> bool:
    """Is `content` a wrapped continuation of `last`?

    Only when `last` *begins* with a prose keyword — a dedicated `why` / `shows`
    line — and `content` is indented deeper than it.

    Deliberately decided by position alone, never by `content`'s first word. An
    earlier version rejected a continuation whose first word happened to be a
    keyword, which silently truncated any sentence beginning "open the higher…",
    "if the overcall…", "then partner…", or "trump shortness…". Prose is English;
    it will collide with every keyword eventually, so the grammar must not look
    at it.

    The cost is that an *inline* prose attribute cannot wrap:

        4H  sp 17+  shows enough for game      <- must fit on one line
          why Partner has shown 6-9.           <- a `why` line may wrap freely

    A deeper line after an inline attribute is read as a new attribute, so a
    wrapped one fails loudly with "unknown attribute" rather than quietly losing
    half a sentence.
    """
    return last.text.split(maxsplit=1)[0] in PROSE_KEYWORDS


def read_file(path: Path, root: Path | None = None) -> list[Node]:
    name = str(path.relative_to(root)) if root else str(path)
    return read_nodes(path.read_text(encoding="utf-8"), name)
