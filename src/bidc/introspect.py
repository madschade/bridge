"""Reading a function's own `match` arms, so a diagnostic cannot drift from it.

Two places in the compiler answer a small fixed vocabulary with a `match` and
then have to tell an author what that vocabulary is: `situation._clause` for the
conditions on an `on` guard, and `expand.Expander._clause_value` for the ones on
a rule's `if`.

Both used to carry the list written out by hand beside the match. That is a
second copy with nothing keeping it honest: a keyword added to the match but not
to the list turns the diagnostic into a lie, telling an author that a condition
the compiler does support is unknown. Reading the patterns means there is only
ever one copy of the vocabulary — the implementation.
"""

from __future__ import annotations

import ast
import pathlib
from functools import cache


@cache
def match_keywords(path: str, func: str) -> tuple[str, ...]:
    """The literal first word of every sequence pattern in `func`'s `match`.

    Patterns in both callers are sequences of words — `["they-opened", cls]` —
    so the head is the keyword. An arm whose head is a capture rather than a
    string contributes nothing and is the caller's to document: the roles arm in
    `_clause`, and the `A == B` form in `_clause_value`.
    """
    tree = ast.parse(pathlib.Path(path).read_text(encoding="utf-8"))
    words: set[str] = set()
    for node in ast.walk(tree):
        if not isinstance(node, ast.FunctionDef) or node.name != func:
            continue
        for match in (m for m in ast.walk(node) if isinstance(m, ast.Match)):
            for case in match.cases:
                head = case.pattern
                if not isinstance(head, ast.MatchSequence) or not head.patterns:
                    continue
                first = head.patterns[0]
                if (
                    isinstance(first, ast.MatchValue)
                    and isinstance(first.value, ast.Constant)
                    and isinstance(first.value.value, str)
                ):
                    words.add(first.value.value)
    return tuple(sorted(words))
