"""Conditions: the words a guard tests a position with, each defined once.

A condition is a pattern of words and slots, and the test that answers it:
`partner-opened 1-major as M` is the words `partner-opened` and `as` with a call
class and a variable in between. A `Conditions` holds a set of them, and its
vocabulary, for an error hint, is their leading words. `matcher.py` holds the
one set, which `on` guards and rules' `if`s both use.
"""

from __future__ import annotations

from collections.abc import Callable, Iterable
from dataclasses import dataclass, field
from enum import Enum, auto
from typing import Any

from bidc.core.lang.call_classes import CALL_CLASSES
from bidc.core.lang.errors import Loc, SourceError


class Slot(Enum):
    """A place in a condition that takes a word of the author's."""

    #: A class of bid, `1-major`, `suit`, or a rule's tag, `@weak-two`: the
    #: bids made by rules carrying that tag.
    CLASS = auto()
    #: A name to bind what the condition finds to: `M`.
    VAR = auto()
    #: A count, compared: `0`, `>=1`, `<=7`.
    COUNT = auto()
    #: Any word: a flag's or a convention's name, a suit.
    WORD = auto()


type Pattern = tuple[str | Slot, ...]


@dataclass(frozen=True, slots=True)
class Condition:
    """One condition: its pattern, and the test it is answered by. The test is
    given the slots' words, in order."""

    pattern: Pattern
    test: Callable[..., bool]

    @property
    def word(self) -> str:
        head = self.pattern[0]
        assert isinstance(head, str)
        return head

    def read(self, words: list[str], loc: Loc | None) -> list[str] | None:
        """The slots' words if `words` fit this pattern, else None."""
        if len(words) != len(self.pattern):
            return None
        out = []
        for word, part in zip(words, self.pattern, strict=True):
            match part:
                case str():
                    if word != part:
                        return None
                case Slot.CLASS:
                    if word not in CALL_CLASSES and not is_tag(word):
                        raise SourceError(
                            loc,
                            f"unknown call class {word!r}",
                            f"one of: {', '.join(sorted(CALL_CLASSES))}, "
                            "or a rule's tag: @weak-two",
                        )
                    out.append(word)
                case Slot.COUNT:
                    compare(0, word, loc)
                    out.append(word)
                case Slot.VAR | Slot.WORD:
                    out.append(word)
        return out


@dataclass(slots=True)
class Conditions:
    """Every condition one kind of guard accepts, by leading word."""

    by_word: dict[str, list[Condition]] = field(default_factory=dict)

    def __call__(self, *pattern: str | Slot) -> Callable[[Callable[..., bool]], Any]:
        """A decorator: the function it decorates answers `pattern`."""

        def add(test: Callable[..., bool]) -> Callable[..., bool]:
            c = Condition(pattern, test)
            self.by_word.setdefault(c.word, []).append(c)
            return test

        return add

    def find(self, words: list[str], loc: Loc | None) -> tuple[Condition, list[str]] | None:
        """The condition `words` are, and its slots' words."""
        for c in self.by_word.get(words[0], ()) if words else ():
            if (args := c.read(words, loc)) is not None:
                return c, args
        return None

    def vocabulary(self) -> tuple[str, ...]:
        """Every condition's leading word."""
        return tuple(sorted(self.by_word))


def is_tag(word: str) -> bool:
    """Is `word` a rule's tag as a guard names it: `@weak-two`?"""
    return len(word) > 1 and word.startswith("@")


def tags_in(words: Iterable[str]) -> set[str]:
    """The tags `words` name, without their `@`."""
    return {w[1:] for w in words if is_tag(w)}


def compare(value: int, count: str, loc: Loc | None = None) -> bool:
    """`value` against a count as a guard writes it: `3`, `>=1`, `<= 7`."""
    count = count.strip()
    try:
        for op in ("<=", ">=", "==", "<", ">"):
            if count.startswith(op):
                n = int(count[len(op) :])
                match op:
                    case "<=":
                        return value <= n
                    case ">=":
                        return value >= n
                    case "==":
                        return value == n
                    case "<":
                        return value < n
                    case _:
                        return value > n
        return value == int(count)
    except ValueError:
        raise SourceError(loc, f"{count!r} is not a count", "write 0, >=1, <=7, ...") from None
