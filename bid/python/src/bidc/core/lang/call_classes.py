"""Call classes: the kinds of bid a guard can name, `partner-opened 1-major`.

Each class is defined once, by its words and the test of a bid it names.
`any` names every call, passes and doubles included. A class says only what a
bid is (its level and strain), never what a system means by it: a guard names
a meaning by the rule's tag instead, `partner-opened @weak-two`.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass

from bridgetypes.calls import Bid, Call
from bridgetypes.suits import Strain


@dataclass(frozen=True, slots=True)
class CallClass:
    """A kind of bid: its words, and which bids it holds for."""

    words: tuple[str, ...]
    holds: Callable[[Bid], bool]


def _notrump(level: int) -> CallClass:
    return CallClass(
        (f"{level}NT", f"{level}N"), lambda b: b.level == level and b.strain is Strain.NOTRUMP
    )


def _major(b: Bid) -> bool:
    return b.strain.suit is not None and b.strain.suit.is_major


def _minor(b: Bid) -> bool:
    return b.strain.suit is not None and b.strain.suit.is_minor


def _suit(b: Bid) -> bool:
    return b.strain.suit is not None


_CLASSES = (
    CallClass(("1-major",), lambda b: b.level == 1 and _major(b)),
    CallClass(("1-minor",), lambda b: b.level == 1 and _minor(b)),
    CallClass(("1-suit",), lambda b: b.level == 1 and _suit(b)),
    *(_notrump(level) for level in (1, 2, 3, 4)),
    CallClass(("2C",), lambda b: b.level == 2 and b.strain is Strain.CLUBS),
    CallClass(("major",), _major),
    CallClass(("minor",), _minor),
    CallClass(("suit",), _suit),
    CallClass(("notrump",), lambda b: b.strain is Strain.NOTRUMP),
)

_BY_WORD = {w: c for c in _CLASSES for w in c.words}

#: Every word a guard can name a class of call with.
CALL_CLASSES = frozenset({"any", *_BY_WORD})


def is_class(call: Call, name: str) -> bool:
    """Does `call` belong to the class `name` names?"""
    if name == "any":
        return True
    return isinstance(call, Bid) and _BY_WORD[name].holds(call)
