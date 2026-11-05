"""`CallRule`: one call and what the system says about it. `Use`: a block's or
ladder's rules, spliced into a rule set."""

from __future__ import annotations

from dataclasses import dataclass, field, replace

from .call_pattern import CallPattern, parse_call_pattern
from .errors import Loc, SourceError
from .forces import Force
from .guard import Clause, parse_if
from .invocation import Invocation
from .subst import subst


@dataclass(slots=True)
class CallRule:
    """One call and everything the system says about it. Its texts are as
    written, placeholders and all, until a binding fills them in."""

    pattern: str  # "2{M}", "1NT", "pass", "X", "XX"
    #: The constraint, as written after the call.
    when: str
    loc: Loc

    shows: list[str] = field(default_factory=list)
    denies: list[str] = field(default_factory=list)
    why: str = ""
    instruction: str = ""
    alias: str = ""  # display override, e.g. "2♣ Stayman"
    convention: str = ""
    priority: str = ""  # an int, or a `{param}` resolved at expansion
    guard: str = ""  # `if ...` state condition

    force: Force | None = None
    asking: str = ""
    agree: str = ""  # suit this call agrees as trump
    sets: set[str] = field(default_factory=set)
    #: The trump suit `sp` and the like read: the enclosing ladder's, once the
    #: rule is spliced into a rule set.
    trump: str = ""
    #: An `else` rule: its constraint must be exactly the hands its siblings
    #: leave. With no constraint of its own, it takes those hands.
    is_else: bool = False

    def call_pattern(self) -> CallPattern:
        """The call, read from `pattern`. Bound rules only."""
        return parse_call_pattern(self.pattern, self.loc)

    def priority_value(self) -> int:
        """The priority, read from `priority`: 0 if none. Bound rules only."""
        if not self.priority:
            return 0
        try:
            return int(self.priority)
        except ValueError:
            raise SourceError(
                self.loc,
                f"priority {self.priority!r} is not a number",
                "priority takes an integer, or a {param} bound to one",
            ) from None

    def conditions(self) -> tuple[Clause, ...]:
        """The `if` clauses. Bound rules only."""
        return parse_if(self.guard)

    def substitute(self, b: dict[str, str]) -> CallRule:
        """Every text of the rule, with the bindings filled in."""
        return replace(
            self,
            pattern=subst(self.pattern, b),
            when=subst(self.when, b),
            shows=[subst(s, b) for s in self.shows],
            denies=[subst(s, b) for s in self.denies],
            why=subst(self.why, b),
            instruction=subst(self.instruction, b),
            alias=subst(self.alias, b),
            convention=subst(self.convention, b),
            priority=subst(self.priority, b),
            guard=subst(self.guard, b),
            asking=subst(self.asking, b),
            agree=subst(self.agree, b),
            sets={subst(s, b) for s in self.sets},
        )


@dataclass(slots=True)
class Use:
    """A `use` line in a rule set: the named block's or ladder's rules, here."""

    invocation: Invocation
    loc: Loc

    def substitute(self, b: dict[str, str]) -> Use:
        return Use(self.invocation.substitute(b), self.loc)
