"""`Program`: a system's declarations, read and before compiling."""

from __future__ import annotations

import difflib
import re
from dataclasses import dataclass, field
from typing import NamedTuple

from .call_rule import CallRule, Use
from .errors import Loc, SourceError
from .rule_set import RuleSet
from .subst import subst


class Def(NamedTuple):
    """A `def`: a named constraint, as written, and where."""

    body: str
    loc: Loc


class Const(NamedTuple):
    """A `const`: a named number, and where it is declared."""

    value: int
    loc: Loc


@dataclass(slots=True)
class Program:
    """Everything parsed, before expansion."""

    system_id: str = ""
    system_name: str = ""
    system_summary: str = ""
    defs: dict[str, Def] = field(default_factory=dict)
    #: Named numbers, filled in as `{name}` once the whole system is read.
    consts: dict[str, Const] = field(default_factory=dict)
    blocks: dict[str, RuleSet] = field(default_factory=dict)
    root: RuleSet | None = None
    #: Situation-keyed rule sets, most specific first (sorted at parse time).
    situations: list[RuleSet] = field(default_factory=list)
    max_depth: int = 24

    def lookup(self, name: str, loc: Loc | None) -> RuleSet:
        rs = self.blocks.get(name)
        if rs is None:
            near = difflib.get_close_matches(name, list(self.blocks), n=1, cutoff=0.6)
            raise SourceError(
                loc,
                f"no block or ladder named {name!r}",
                f"did you mean {near[0]!r}?" if near else "declare it with `block` or `ladder`",
            )
        return rs

    def fill_consts(self) -> None:
        """Fill in every `{name}` a `const` names, in every rule set and `def`.
        Done once the whole system is read, so a `replace const` in a system
        that extends another changes every rule that uses it. A placeholder
        left in a situation afterwards names nothing: a misspelt const."""
        values = {name: str(c.value) for name, c in self.consts.items()}
        sets = [*self.blocks.values(), *self.situations, *([self.root] if self.root else [])]
        for rs in sets:
            names = {*rs.params, *_CAPTURE.findall(rs.guard)}
            for name in names & values.keys():
                raise SourceError(
                    rs.loc,
                    f"{name!r} is both a const and a variable of {rs.kind} {rs.name!r}",
                    "rename one of them",
                )
        self.blocks = {name: rs.fill(values) for name, rs in self.blocks.items()}
        self.situations = [rs.fill(values) for rs in self.situations]
        if self.root:
            self.root = self.root.fill(values)
        self.defs = {name: Def(subst(d.body, values), d.loc) for name, d in self.defs.items()}
        for rs in [*self.situations, *([self.root] if self.root else [])]:
            captured = set(_CAPTURE.findall(rs.guard))
            for rule in rs.rules:
                for name in _placeholders(rule) - captured:
                    raise SourceError(
                        rule.loc,
                        f"{{{name}}} is neither a const nor a variable the situation captures",
                        f"declare it with `const {name} <number>`, or capture it with `as {name}`",
                    )


#: A variable a situation's guard captures: `partner-opened 1-major as M`.
_CAPTURE = re.compile(r"\bas ([A-Za-z][\w-]*)")

#: A placeholder: `{M}`, `{M:name}`, `{game}`.
_PLACEHOLDER = re.compile(r"\{([A-Za-z][\w-]*)(?::\w+)?\}")


def _placeholders(rule: CallRule | Use) -> set[str]:
    """The names of the placeholders in a rule's texts."""
    if isinstance(rule, Use):
        texts = [*rule.invocation.args.values(), *rule.invocation.positional]
    else:
        texts = [
            rule.pattern,
            rule.when,
            *rule.shows,
            *rule.denies,
            rule.why,
            rule.instruction,
            rule.alias,
            rule.convention,
            rule.priority,
            rule.guard,
            rule.asking,
            rule.agree,
            *rule.sets,
        ]
    return {m for text in texts for m in _PLACEHOLDER.findall(text)}
