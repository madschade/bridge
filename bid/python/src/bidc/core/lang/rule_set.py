"""`RuleSet`: a named, parameterised group of call rules — a block, a ladder,
the openings, or an `on` situation."""

from __future__ import annotations

from dataclasses import dataclass, replace
from enum import StrEnum

from .call_rule import CallRule, Use
from .errors import Loc, SourceError
from .invocation import Invocation
from .subst import subst


class RuleSetKind(StrEnum):
    BLOCK = "block"
    LADDER = "ladder"
    #: The openings: the rules for the first call of the auction.
    ROOT = "root"
    #: An `on` situation: a guard, matched against each position's state.
    ON = "on"


@dataclass(slots=True)
class RuleSet:
    """A named, parameterised set of call rules."""

    name: str
    params: list[str]
    rules: list[CallRule | Use]
    loc: Loc
    kind: RuleSetKind
    cover: bool = False
    #: An `on` set that applies only where no other situation does: a general
    #: principle, which any specific agreement outranks.
    fallback: bool = False
    #: An `on` set that gives calls to some hands and leaves the rest to the
    #: `fallback` situation of the same position, if one matches.
    partial: bool = False
    domain: str = ""  # constraint restricting the hands this set claims
    trump: str = ""  # param or suit supplying the implicit trump for `sp`
    #: For an `on` set: the situation it describes. The compiler matches this
    #: against each position's state instead of being told where to apply.
    guard: str = ""

    def bind_invocation(self, inv: Invocation) -> RuleSet:
        return self.bind(inv.resolve(self.params, self.loc))

    def bind(self, args: dict[str, str]) -> RuleSet:
        """The set with its parameters bound: every one, and nothing else."""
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
        return self.bind_situation(args)

    def fill(self, bindings: dict[str, str]) -> RuleSet:
        """The set with `bindings` filled in everywhere, its parameters still
        unbound: how a system's `const`s are filled in."""
        return replace(
            self,
            rules=[r.substitute(bindings) for r in self.rules],
            domain=subst(self.domain, bindings),
            trump=subst(self.trump, bindings),
            guard=subst(self.guard, bindings),
        )

    def bind_situation(self, bindings: dict[str, str]) -> RuleSet:
        """The set with the variables a situation guard captured (`... as M`)
        filled in, or a ladder's arguments."""
        return replace(
            self,
            params=[],
            rules=[r.substitute(bindings) for r in self.rules],
            domain=subst(self.domain, bindings),
            trump=subst(self.trump, bindings),
        )
