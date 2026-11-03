"""`strategy.json`: a compiled strategy as the JSON a runtime interprets."""

from __future__ import annotations

from typing import Any

from playc.core.compile import Compiled
from playc.core.lang import Rule, Strategy

#: Bumped when the compiled JSON changes in a way a runtime must know about.
FORMAT = 2


def body_json(strategy: Strategy) -> dict[str, Any]:
    """How one strategy plays. Situations are in the order a runtime consults
    them: most specific first. A runtime walks the ones that apply to the turn,
    and in each the rules in order, and follows the first rule that applies
    and yields a card."""
    situations = sorted(strategy.situations, key=lambda s: -s.specificity)
    return {
        "visibility": str(strategy.visibility),
        "situations": [
            {"on": sit.on, "at": str(sit.loc), "rules": [_rule_json(r) for r in sit.rules]}
            for sit in situations
        ],
    }


def to_json(compiled: Compiled) -> dict[str, Any]:
    """The compiled strategy, with every strategy its look-aheads reach."""
    s = compiled.strategy
    return {
        "format": FORMAT,
        "id": s.id,
        "name": s.name or s.id,
        "summary": s.summary,
        **({"extends": s.extends} if s.extends else {}),
        **({"agreements": s.plays} if s.plays else {}),
        **body_json(s),
        "library": {
            sid: body_json(other) for sid, other in sorted(compiled.library.items()) if sid != s.id
        },
    }


def _rule_json(rule: Rule) -> dict[str, Any]:
    out: dict[str, Any] = {"play": rule.cards}
    if rule.direction:
        out[rule.direction] = rule.measure
    if rule.when is not None:
        out["when"] = rule.when
    if rule.chance is not None:
        out["chance"] = rule.chance
    if rule.look_ahead:
        out["lookAhead"] = {"with": rule.look_ahead.strategy, "tricks": rule.look_ahead.tricks}
    if rule.deals:
        out["deals"] = rule.deals
    if rule.why:
        out["why"] = rule.why
    out["at"] = str(rule.loc)
    return out
