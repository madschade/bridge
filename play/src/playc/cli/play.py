"""`playc play`: play random deals with strategies in the four seats."""

from __future__ import annotations

from pathlib import Path

from bridgetypes.contract import Contract
from bridgetypes.deal import hand_pbn, random_deal
from bridgetypes.rng import Rng
from bridgetypes.seats import Seat, Side
from playc.core.engine import Table
from playc.core.lines import SourceError
from playc.export.strategy import to_json
from playc.runtime.bot import Bot, BotPlayer, Decision

from .common import compile_reporting


def _bot(src: Path, sid: str, choices: dict[str, str]) -> Bot:
    compiled = compile_reporting(src, sid, choices)
    if compiled.errors:
        raise SourceError(None, f"strategy {sid!r} does not compile")
    return Bot(to_json(compiled))


def cmd_play(args) -> int:
    ns = _bot(args.src, args.ns, _choices(args.ns_agree))
    ew = _bot(args.src, args.ew or args.ns, _choices(args.ew_agree))
    contract = Contract.parse(args.contract, args.declarer)
    rng = Rng(args.seed)
    made = total = 0
    print(f"{contract}: NS {_team(ns)}, EW {_team(ew)}, {args.deals} deal(s), seed {args.seed}")
    for n in range(1, args.deals + 1):
        table = Table(random_deal(rng), contract)
        seats = {s: BotPlayer(ns if s.side is Side.NS else ew, rng.fork()) for s in Seat}
        if args.show:
            _show_hands(table)
        while not table.done:
            seat = seats[table.player]
            to_play = table.to_play
            card = seat.choose(table.view(table.player, seat.visibility))
            if args.show and seat.last is not None:
                _show_decision(table, to_play, seat.last)
            table.apply(card)
        tricks = table.won_by("declarer")
        made += tricks >= contract.tricks_needed
        total += tricks
        print(f"{n:4}  {tricks:2} tricks  {_result(tricks, contract):>4}")
    print(f"made {made}/{args.deals}  ·  average {total / args.deals:.2f} tricks")
    return 0


def _choices(pairs: list[str]) -> dict[str, str]:
    """`--ns-agree signals=upside-down`, each given once per agreement."""
    out: dict[str, str] = {}
    for pair in pairs:
        aid, sep, cid = pair.partition("=")
        if not sep or not aid or not cid:
            raise SourceError(None, f"expected <agreement>=<convention>, found {pair!r}")
        if aid in out:
            raise SourceError(None, f"{aid!r} is chosen twice")
        out[aid] = cid
    return out


def _team(bot: Bot) -> str:
    """A strategy and the conventions it plays: `basic (leads fourth-best, signals standard)`."""
    agreed = bot.compiled.get("agreements", {})
    played = ", ".join(f"{a} {c}" for a, c in sorted(agreed.items()))
    return f"{bot.id} ({played})" if played else bot.id


def _result(tricks: int, contract: Contract) -> str:
    diff = tricks - contract.tricks_needed
    return "=" if diff == 0 else f"+{diff}" if diff > 0 else str(diff)


def _show_hands(table: Table) -> None:
    declarer = table.contract.declarer
    for s in Seat:
        role = "declarer" if s == declarer else "dummy" if s == declarer.partner else ""
        print(f"      {s} {hand_pbn(table.deal[s]):<20} {role}")


def _show_decision(table: Table, to_play: str, d: Decision) -> None:
    """One card, the rule that chose it, and what it weighed."""
    trick = len(table.tricks) + 1
    head = f"{trick:2}." if not table.current.cards else "   "
    line = f"      {head} {to_play} {d.card}  {d.at}"
    if d.why:
        line += f"  {d.why}"
    print(line)
    if len(d.values) > 1:
        weighed = "  ".join(f"{c} {v:g}" for c, v in sorted(d.values.items(), key=lambda x: -x[1]))
        print(f"             weighed: {weighed}")
