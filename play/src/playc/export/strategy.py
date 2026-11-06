"""`strategy.json`: a compiled strategy as the JSON a runtime interprets."""

from __future__ import annotations

from playc.core.compile import Compiled
from playc.core.compiled import BodyJson, HeadJson, RuleBody, RuleJson, StrategyJson
from playc.core.lang import Rule, Strategy

#: Bumped when the compiled JSON changes in a way a runtime must know about.
FORMAT = 2


def body_json(strategy: Strategy) -> BodyJson:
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


def to_json(compiled: Compiled) -> StrategyJson:
    """The compiled strategy, with every strategy its look-aheads reach."""
    s = compiled.strategy
    head: HeadJson = {"format": FORMAT, "id": s.id, "name": s.name or s.id, "summary": s.summary}
    if s.extends:
        head["extends"] = s.extends
    if s.plays:
        head["agreements"] = s.plays
    return {
        **head,
        **body_json(s),
        "library": {
            sid: body_json(other) for sid, other in sorted(compiled.library.items()) if sid != s.id
        },
    }


def _rule_json(rule: Rule) -> RuleJson:
    out: RuleBody = {"play": rule.cards}
    if rule.measure is not None:
        if rule.direction == "maximizing":
            out["maximizing"] = rule.measure
        else:
            out["minimizing"] = rule.measure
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
    return {**out, "at": str(rule.loc)}
