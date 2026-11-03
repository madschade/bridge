"""Source reading: comments, indentation, and locations for diagnostics.

`.play` files are line-oriented and indentation-structured, like `.bid` files:
strip `#` comments, group lines into a tree by indent, and keep a `Loc` on
every node so a later error can point at its file and line. A line indented
deeper than a prose line (`why`, `name`, `summary`) continues that prose.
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
        return self.text.split(maxsplit=1)[0] if self.text else ""

    @property
    def rest(self) -> str:
        parts = self.text.split(maxsplit=1)
        return parts[1].strip() if len(parts) > 1 else ""

    def error(self, message: str, hint: str = "") -> SourceError:
        return SourceError(self.loc, message, hint)


PROSE_KEYWORDS = frozenset({"why", "name", "summary"})


def read_nodes(text: str, filename: str) -> list[Node]:
    roots: list[Node] = []
    stack: list[Node] = []
    last: Node | None = None
    for lineno, raw in enumerate(text.splitlines(), start=1):
        stripped = raw.split("#", 1)[0].rstrip()
        if not stripped.strip():
            continue
        indent = len(stripped) - len(stripped.lstrip())
        content = stripped.strip()
        if last is not None and indent > last.indent and last.head in PROSE_KEYWORDS:
            last.text = f"{last.text} {content}"
            continue
        node = Node(content, Loc(filename, lineno), indent)
        while stack and stack[-1].indent >= indent:
            stack.pop()
        (stack[-1].children if stack else roots).append(node)
        stack.append(node)
        last = node
    return roots


def read_file(path: Path, root: Path) -> list[Node]:
    return read_nodes(path.read_text(encoding="utf-8"), str(path.relative_to(root)))
