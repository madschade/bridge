"""The attributes a call rule can carry (`shows`, `priority`, `forcing`, ...)
and the fields of a `system` declaration (`name`, `summary`, `max-depth`).

Each is defined once, here: its word, any other words for it, whether its value
is prose, and what its value sets. The parser looks a word up in `ATTRIBUTES`;
the line reader asks `PROSE_WORDS` which lines may wrap; error hints list the
words from the same table.

A prose attribute's value is the rest of its line, and only a prose line may
continue onto a deeper line beneath it.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass

from .call_rule import CallRule
from .errors import Loc, SourceError
from .forces import FORCE_WORDS, Force
from .program import Program


@dataclass(frozen=True, slots=True)
class Attribute:
    """An attribute of a call rule: the word that starts it, and what its value
    sets on the rule."""

    word: str
    set: Callable[[CallRule, str, Loc], None]
    #: Other words for it.
    aliases: tuple[str, ...] = ()
    #: Its value is prose: the rest of the line, which may wrap.
    prose: bool = False

    @property
    def words(self) -> tuple[str, ...]:
        return (self.word, *self.aliases)


def _phrases(value: str) -> list[str]:
    """`a; b` -> ["a", "b"]: several things shown, or denied, on one line."""
    return [p.strip() for p in value.split(";") if p.strip()]


def _shows(rule: CallRule, value: str, loc: Loc) -> None:
    rule.shows += _phrases(value)


def _denies(rule: CallRule, value: str, loc: Loc) -> None:
    rule.denies += _phrases(value)


def _why(rule: CallRule, value: str, loc: Loc) -> None:
    rule.why = f"{rule.why} {value}".strip()


def _instruction(rule: CallRule, value: str, loc: Loc) -> None:
    rule.instruction = value


def _alias(rule: CallRule, value: str, loc: Loc) -> None:
    rule.alias = value


def _guard(rule: CallRule, value: str, loc: Loc) -> None:
    rule.guard = value


def _priority(rule: CallRule, value: str, loc: Loc) -> None:
    # Kept as text: a ladder may take its priority as a parameter (`priority
    # {prio}`), which is known only once arguments are bound.
    rule.priority = value.strip()


def _forcing(rule: CallRule, value: str, loc: Loc) -> None:
    key = (value or "forcing").strip().lower()
    if key not in FORCE_WORDS:
        raise SourceError(
            loc, f"unknown forcing level {value!r}", f"one of: {', '.join(sorted(FORCE_WORDS))}"
        )
    rule.force = FORCE_WORDS[key]


def _asking(rule: CallRule, value: str, loc: Loc) -> None:
    rule.asking = value
    rule.force = Force.ASKING


def _agree(rule: CallRule, value: str, loc: Loc) -> None:
    # Kept as written: upper-casing here would turn the placeholder `{m}` into
    # `{M}`, which no binding then fills. The suit is read at expansion, once
    # the value is a real suit letter.
    rule.agree = value.strip()


def _sets(rule: CallRule, value: str, loc: Loc) -> None:
    rule.sets |= set(value.split())


def _else(rule: CallRule, value: str, loc: Loc) -> None:
    if value.strip():
        raise SourceError(
            loc,
            "`else` takes no value",
            "write the rule's own constraint on the call line; `else` asserts it "
            "equals the complement of its siblings",
        )
    rule.is_else = True


def _use(rule: CallRule, value: str, loc: Loc) -> None:
    raise SourceError(
        loc,
        "`use` goes on a line of its own in the rule set",
        "it brings in a block's or ladder's rules beside this one",
    )


ATTRIBUTES: tuple[Attribute, ...] = (
    Attribute("shows", _shows, prose=True),
    Attribute("denies", _denies, prose=True),
    Attribute("why", _why, prose=True),
    Attribute("instruction", _instruction, prose=True),
    Attribute("alias", _alias),
    Attribute("if", _guard, aliases=("where", "when")),
    Attribute("priority", _priority),
    Attribute("forcing", _forcing),
    Attribute("asking", _asking),
    Attribute("agree", _agree),
    Attribute("sets", _sets),
    Attribute("else", _else),
    Attribute("use", _use),
)

#: Each attribute by every word for it.
BY_WORD: dict[str, Attribute] = {w: a for a in ATTRIBUTES for w in a.words}


@dataclass(frozen=True, slots=True)
class SystemField:
    """A field of the `system` declaration, and what its value sets."""

    word: str
    set: Callable[[Program, str, Loc], None]
    prose: bool = False


def _name(p: Program, value: str, loc: Loc) -> None:
    p.system_name = value


def _summary(p: Program, value: str, loc: Loc) -> None:
    p.system_summary = value


def _extends(p: Program, value: str, loc: Loc) -> None:
    """Read by the loader (`sources.read_sources`), which reads the system
    named here first."""


def _max_depth(p: Program, value: str, loc: Loc) -> None:
    if not value.isdigit():
        raise SourceError(loc, f"max-depth is a number of calls, given {value!r}")
    p.max_depth = int(value)


SYSTEM_FIELDS: dict[str, SystemField] = {
    f.word: f
    for f in (
        SystemField("name", _name, prose=True),
        SystemField("summary", _summary, prose=True),
        SystemField("max-depth", _max_depth),
        SystemField("extends", _extends),
    )
}

#: The words whose lines are prose: may wrap onto a deeper line.
PROSE_WORDS = frozenset(
    {w for a in ATTRIBUTES if a.prose for w in a.words}
    | {f.word for f in SYSTEM_FIELDS.values() if f.prose}
)
