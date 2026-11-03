"""Compiling a strategy to TypeScript: one module per strategy.

The JSON in `strategy.json` describes a strategy for a runtime to interpret.
This backend compiles the same thing to code instead: each strategy becomes a
module whose `choose` is the strategy's situations and rules as straight-line
TypeScript, every expression written out as a call on the runtime's facts, and
every look-ahead a direct call of the compiled strategy it names.

What the modules are written in — cards, the table, the facts, choosing among
candidates and looking ahead — is `ts/runtime.ts`, shipped beside them. It is
the TypeScript twin of the Python runtime, and `playc conform` holds both to
the same conformance cases.

    out/ts/runtime.ts     the primitives (copied)
    out/ts/<id>.ts        one compiled strategy
    out/ts/index.ts       every strategy, by id
"""

from __future__ import annotations

import json
import re
from pathlib import Path
from typing import Any

from playc.core.compile import Compiled

from .strategy import body_json

#: The TypeScript runtime, the twin of `playc.runtime.bot`, and its conformance runner.
TS = Path(__file__).resolve().parents[1] / "runtime" / "ts"
RUNTIME = TS / "runtime.ts"
CONFORM = TS / "conform.ts"

Expr = dict[str, Any]


def ident(sid: str) -> str:
    """A strategy id as a TypeScript identifier: `double-dummy` -> `S_double_dummy`."""
    return "S_" + re.sub(r"\W", "_", sid)


def lit(value: Any) -> str:
    """A JSON value as a TypeScript literal."""
    return json.dumps(value, ensure_ascii=False)


# --- expressions -------------------------------------------------------------
# Each is compiled to a TypeScript expression over `v` (the view) and `it` (the
# candidate being judged, empty outside a measure).

CMP = {"=": "===", "!=": "!==", "<": "<", "<=": "<=", ">": ">", ">=": ">="}


def cards(e: Expr) -> str:
    if "set" in e:
        name = e["set"]
        if name == "it":
            return "it"
        if "seat" in e:
            return f"R.seatSets[{lit(name)}](v, R.seatWords[{lit(e['seat'])}](v))"
        return f"R.sets[{lit(name)}](v)"
    of = cards(e["of"])
    if "pick" in e:
        return f"R.picked(v, {of}, {lit(e['pick'])}, {e['n']})"
    if "in" in e:
        return f"R.inSuit({of}, {suit(e['in'])})"
    if "not-in" in e:
        return f"R.notInSuit({of}, {suit(e['not-in'])})"
    if "above" in e:
        return f"R.above({of}, {cards(e['above'])})"
    if "below" in e:
        return f"R.below({of}, {cards(e['below'])})"
    if "except" in e:
        return f"R.without({of}, {cards(e['except'])})"
    if "filter" in e:
        return f"R.filters[{lit(e['filter'])}](v, {of})"
    if "heading" in e:
        return f"R.heading({of}, {e['heading']})"
    raise ValueError(f"not a set of cards: {e}")


def suit(e: Expr) -> str:
    if "suit" in e:
        return f"R.suits[{lit(e['suit'])}](v)"
    return f"R.suitOf({cards(e['suit-of'])})"


def number(e: Expr) -> str:
    if "num" in e:
        return lit(e["num"])
    if "count" in e:
        return f"{cards(e['count'])}.size"
    if "rank" in e:
        return f"R.rankOf({cards(e['rank'])})"
    if "number" in e:
        return f"R.numbers[{lit(e['number'])}](v)"
    a, b = (number(x) for x in e["args"])
    return f"({a} {e['op']} {b})"


def test(e: Expr) -> str:
    if "and" in e:
        return "(" + " && ".join(test(x) for x in e["and"]) + ")"
    if "not" in e:
        return f"!{test(e['not'])}"
    if "any" in e:
        return f"({cards(e['any'])}.size > 0)"
    if "no" in e:
        return f"({cards(e['no'])}.size === 0)"
    if "test" in e:
        return f"R.conditions[{lit(e['test'])}](v)"
    a, b = (number(x) for x in e["args"])
    return f"({a} {CMP[e['cmp']]} {b})"


# --- strategies --------------------------------------------------------------


def _on(on: dict[str, Any]) -> str:
    """An `on` as a test of the turn's cell."""
    if not on:
        return "true"
    return " && ".join(f"cell.{k} === {lit(v)}" for k, v in on.items())


def _rule(rule: dict[str, Any], sid: str, indent: str) -> list[str]:
    """One rule: if it applies and names a legal card, it decides."""
    guards = []
    if "when" in rule:
        guards.append(test(rule["when"]))
    if "chance" in rule:
        # Drawn only once `when` holds, as the Python runtime does.
        guards.append(f"rng.below(100) < {rule['chance']}")
    direction = next((d for d in ("maximizing", "minimizing") if d in rule), None)
    if direction is None:
        judge = "null"
    else:
        measure = f"(v: R.View, it: R.CardSet) => {number(rule[direction])}"
        ahead = rule.get("lookAhead")
        if ahead is None:
            judge = f"(c: R.Card) => ({measure})(v, new Set([c]))"
        else:
            target = "self" if ahead["with"] == sid else ident(ahead["with"])
            spec = (
                f"{{ choose: {target}.choose, visibility: {target}.visibility, "
                f"tricks: {lit(ahead['tricks'])}, deals: {lit(rule.get('deals'))} }}"
            )
            judge = f"(c: R.Card) => R.lookAhead(v, c, rng, ctx, {spec}, {measure})"
    body = [
        f"// {rule['at']}" + (f"  {rule['why']}" if rule.get("why") else ""),
        "{",
        f"  const cands = R.candidates({cards(rule['play'])}, legal)",
        "  if (cands.length) {",
        f"    return R.decide(cands, rng, {lit(direction)}, {judge}, "
        f"{lit(rule['at'])}, {lit(rule.get('why', ''))})",
        "  }",
        "}",
    ]
    if guards:
        body = [body[0], f"if ({' && '.join(guards)}) {{", *("  " + b for b in body[1:]), "}"]
    return [indent + line for line in body]


def module(compiled: Compiled) -> str:
    """The TypeScript module for one compiled strategy."""
    s = compiled.strategy
    body = body_json(s)
    targets = {
        r["lookAhead"]["with"]
        for sit in body["situations"]
        for r in sit["rules"]
        if "lookAhead" in r
    }
    others = sorted(targets - {s.id})
    lines = [
        f"// Compiled by playc from strategies/{s.id}/. Do not edit: change the",
        "// .play source and rebuild.",
        "",
        "import * as R from './runtime.ts'",
        *(f"import * as {ident(o)} from './{o}.ts'" for o in others),
        "",
        f"export const id = {lit(s.id)}",
        f"export const name = {lit(s.name or s.id)}",
        f"export const summary = {lit(s.summary)}",
        f"export const visibility: R.Visibility = {lit(body['visibility'])}",
        *(["", "const self = { choose, visibility }"] if s.id in targets else []),
        "",
        "export function choose(v: R.View, rng: R.Rng, ctx: R.Ctx = R.TOP): R.Decision {",
        "  R.checkVisibility(v, visibility, id)",
        "  const cell = R.situation(v)",
        "  const legal = new Set(v.legal())",
    ]
    for sit in body["situations"]:
        lines.append("")
        lines.append(f"  // on {_on_text(sit['on'])}  ({sit['at']})")
        lines.append(f"  if ({_on(sit['on'])}) {{")
        for rule in sit["rules"]:
            lines.extend(_rule(rule, s.id, "    "))
        lines.append("  }")
    lines += [
        "",
        "  // The compiler proves every turn reaches a rule that always yields a card.",
        f"  throw new Error({lit(s.id + ': no rule produced a card')})",
        "}",
        "",
    ]
    return "\n".join(lines)


def _on_text(on: dict[str, Any]) -> str:
    return ", ".join(f"{k} {lit(v)}" for k, v in on.items()) or "any"


def index(ids: list[str]) -> str:
    lines = [
        "// Compiled by playc: every strategy, by id. Do not edit.",
        "",
        "import type { Strategy } from './runtime.ts'",
        *(f"import * as {ident(i)} from './{i}.ts'" for i in ids),
        "",
        "export const strategies: Record<string, Strategy> = {",
        *(f"  {lit(i)}: {ident(i)}," for i in ids),
        "}",
        "",
    ]
    return "\n".join(lines)


def write(out: Path, compiled: dict[str, Compiled], *, fresh: bool) -> list[Path]:
    """Write `out/ts/`: the runtime, one module per strategy, and the index.

    `fresh` (every strategy being built) first removes modules left by
    strategies that no longer exist. Otherwise the modules already there are
    kept, and the index lists them all.
    """
    ts = out / "ts"
    if fresh and ts.exists():
        for old in ts.glob("*.ts"):
            old.unlink()
    ts.mkdir(parents=True, exist_ok=True)
    written = [ts / "runtime.ts"]
    written[0].write_text(
        "// Copied by playc from play/src/playc/runtime/ts/runtime.ts. Do not edit: change\n"
        "// it there and rebuild.\n\n" + RUNTIME.read_text()
    )
    for sid, c in sorted(compiled.items()):
        path = ts / f"{sid}.ts"
        path.write_text(module(c))
        written.append(path)
    ids = sorted(p.stem for p in ts.glob("*.ts") if p.stem not in ("runtime", "index"))
    (ts / "index.ts").write_text(index(ids))
    written.append(ts / "index.ts")
    return written
