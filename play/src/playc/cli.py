"""`playc` — the command line. Each command is described by its argparse help."""

from __future__ import annotations

import argparse
import hashlib
import json
import shutil
import subprocess
import sys
from pathlib import Path

from . import editor, tsgen
from .cards import SEATS, hand_pbn, partner, random_deal
from .compile import Compiled, compile_strategy, conventions_dir, discover, to_json
from .conformance import board_cases, generate, verify, verify_boards
from .engine import Contract, Table
from .lines import SourceError
from .rng import Rng
from .runtime import Bot, BotSeat, Decision, LoadError

ROOT = Path(__file__).resolve().parents[2]
#: One directory per strategy, `strategies/<id>/*.play`, each compiled to its
#: own `out/<id>/`.
DEFAULT_SRC = ROOT / "strategies"
DEFAULT_OUT = ROOT / "out"


def _compile(src: Path, sid: str, choices: dict[str, str] | None = None) -> Compiled:
    compiled = compile_strategy(src, sid, choices)
    for d in compiled.diagnostics:
        print(d.render(), file=sys.stderr)
    return compiled


def _ids(args) -> list[str]:
    return [args.strategy] if getattr(args, "strategy", None) else discover(args.src)


def cmd_check(args) -> int:
    code = 0
    for sid in _ids(args):
        compiled = _compile(args.src, sid)
        failed = compiled.errors or (args.strict and compiled.warnings)
        status = "FAIL" if failed else "PASS"
        print(
            f"{status}  {sid}: {len(compiled.errors)} error(s), {len(compiled.warnings)} warning(s)"
        )
        code |= 1 if failed else 0
    return code


#: In the output directory: the fingerprint of everything a full build was made
#: from. A build whose fingerprint matches, with its outputs in place, is current.
FINGERPRINT = ".playc-fingerprint"


def _fingerprint(args) -> str:
    """A hash of everything a full build is made from: every strategy and
    convention, the compiler and both runtimes (the TypeScript is generated from
    and shipped with them), and the conformance seed."""
    h = hashlib.sha256()
    package = Path(__file__).parent
    for f in sorted([*package.glob("*.py"), *package.glob("ts/*.ts")]):
        h.update(f"compiler {f.relative_to(package)}\n".encode() + f.read_bytes())
    src = args.src.resolve()
    for f in sorted(src.rglob("*.play")):
        h.update(f"source {f.relative_to(src)}\n".encode() + f.read_bytes())
    conventions = conventions_dir(src)
    for f in sorted(conventions.rglob("*.play")):
        h.update(f"convention {f.relative_to(conventions)}\n".encode() + f.read_bytes())
    h.update(f"seed {args.seed}".encode())
    return h.hexdigest()


def _outputs(args) -> list[Path]:
    """What a full build writes, to tell a current build from a partial one."""
    ids = discover(args.src)
    return [
        *(args.out / sid / name for sid in ids for name in ("strategy.json", "conformance.json")),
        *(args.out / "ts" / f"{name}.ts" for name in (*ids, "runtime", "index")),
    ]


def cmd_build(args) -> int:
    # A full build skips when nothing it is made from has changed. A build of
    # one strategy always runs, and leaves no fingerprint.
    marker = args.out / FINGERPRINT
    fingerprint = None if args.strategy else _fingerprint(args)
    if (
        fingerprint
        and not args.rebuild
        and marker.is_file()
        and marker.read_text().strip() == fingerprint
        and all(p.is_file() for p in _outputs(args))
    ):
        print(
            f"up to date in {args.out} (strategies and compiler unchanged); --rebuild to build anyway"
        )
        return 0
    marker.unlink(missing_ok=True)
    code = 0
    #: Every strategy built, and every one their look-aheads reach, for the
    #: TypeScript modules: a module imports the ones it looks ahead with.
    modules: dict[str, Compiled] = {}
    for sid in _ids(args):
        compiled = _compile(args.src, sid)
        if compiled.errors:
            print(f"FAIL  {sid}: not written")
            code = 1
            continue
        out = args.out / sid
        out.mkdir(parents=True, exist_ok=True)
        data = to_json(compiled)
        (out / "strategy.json").write_text(json.dumps(data, indent=2) + "\n")
        cases = generate(Bot(data), seed=args.seed)
        (out / "conformance.json").write_text(json.dumps(cases, indent=1) + "\n")
        print(f"wrote {out}/: strategy.json, conformance.json ({len(cases['cases'])} cases)")
        for other, strategy in compiled.library.items():
            modules.setdefault(other, Compiled(strategy, compiled.library))
    if modules:
        ts = tsgen.write(args.out, modules, fresh=not args.strategy)
        print(f"wrote {args.out / 'ts'}/: runtime.ts, index.ts, {len(ts) - 2} strategy module(s)")
        (args.out / "boards.json").write_text(json.dumps(board_cases(), indent=1) + "\n")
    if fingerprint and code == 0:
        marker.write_text(fingerprint + "\n")
    return code


def cmd_conform(args) -> int:
    code = 0
    if args.runtime in ("py", "all"):
        for d in sorted(p for p in args.out.iterdir() if (p / "conformance.json").exists()):
            if args.strategy and d.name != args.strategy:
                continue
            bot = Bot(json.loads((d / "strategy.json").read_text()))
            problems = verify(bot, json.loads((d / "conformance.json").read_text()))
            for p in problems:
                print(f"  {p}")
            print(f"{'FAIL' if problems else 'PASS'}  {d.name} (py): {len(problems)} mismatch(es)")
            code |= 1 if problems else 0
        boards = args.out / "boards.json"
        if boards.exists() and not args.strategy:
            problems = verify_boards(json.loads(boards.read_text()))
            for p in problems:
                print(f"  {p}")
            print(f"{'FAIL' if problems else 'PASS'}  boards (py): {len(problems)} mismatch(es)")
            code |= 1 if problems else 0
    if args.runtime in ("ts", "all"):
        node = shutil.which("node")
        if node is None:
            print("FAIL  ts: node is not on PATH (22.18+ runs the .ts modules directly)")
            return 1
        if not (args.out / "ts" / "index.ts").exists():
            print(f"FAIL  ts: no compiled modules in {args.out / 'ts'}; run `playc build`")
            return 1
        cmd = [node, str(tsgen.CONFORM), str(args.out), *([args.strategy] if args.strategy else [])]
        sys.stdout.flush()
        code |= 1 if subprocess.run(cmd, check=False).returncode else 0
    return code


def _bot(src: Path, sid: str, choices: dict[str, str]) -> Bot:
    compiled = _compile(src, sid, choices)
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
        seats = {s: BotSeat(ns if s in "NS" else ew, rng.fork()) for s in SEATS}
        if args.show:
            _show_hands(table)
        while not table.done:
            seat = seats[table.player]
            to_play = table.to_play
            card = seat.choose(table.view(table.player, seat.visibility))
            if args.show:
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
    for s in SEATS:
        role = "declarer" if s == declarer else "dummy" if s == partner(declarer) else ""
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


def cmd_editor_install(args) -> int:
    print(editor.install(args.editor, args.extensions_dir, copy=args.copy))
    return 0


def cmd_editor_uninstall(args) -> int:
    print(editor.uninstall(args.editor, args.extensions_dir))
    return 0


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="playc", description="compile bridge card-play strategies")
    ap.add_argument(
        "--src",
        type=Path,
        default=DEFAULT_SRC,
        help="strategies directory; conventions are read from conventions/ beside it",
    )
    sub = ap.add_subparsers(dest="cmd", required=True)

    c = sub.add_parser("check", help="compile and report; non-zero exit on error")
    c.add_argument("strategy", nargs="?", help="one strategy; every one when omitted")
    c.add_argument("--strict", action="store_true", help="treat warnings as errors")
    c.set_defaults(fn=cmd_check)

    b = sub.add_parser(
        "build",
        help="write out/<id>/strategy.json and conformance.json, and the TypeScript in out/ts/",
    )
    b.add_argument("strategy", nargs="?", help="one strategy; every one when omitted")
    b.add_argument("--out", type=Path, default=DEFAULT_OUT)
    b.add_argument("--seed", type=int, default=1, help="seed for the conformance cases")
    b.add_argument(
        "--rebuild",
        action="store_true",
        help="build even when the output is up to date (strategies and compiler unchanged)",
    )
    b.set_defaults(fn=cmd_build)

    k = sub.add_parser("conform", help="check the runtimes against the built conformance cases")
    k.add_argument("strategy", nargs="?", help="one strategy; every one when omitted")
    k.add_argument("--out", type=Path, default=DEFAULT_OUT)
    k.add_argument(
        "--runtime",
        choices=("py", "ts", "all"),
        default="all",
        help="the Python runtime, the compiled TypeScript, or both",
    )
    k.set_defaults(fn=cmd_conform)

    p = sub.add_parser("play", help="play random deals with strategies in the four seats")
    p.add_argument("ns", help="strategy for North-South")
    p.add_argument(
        "ew", nargs="?", help="strategy for East-West; the same as North-South when omitted"
    )
    p.add_argument("--contract", default="3N", help="e.g. 3N, 4S, 4SX")
    p.add_argument("--declarer", default="S", choices=list(SEATS))
    p.add_argument("--deals", type=int, default=10)
    p.add_argument("--seed", type=int, default=1)
    p.add_argument("--show", action="store_true", help="print each deal and its tricks")
    for side in ("ns", "ew"):
        p.add_argument(
            f"--{side}-agree",
            action="append",
            default=[],
            metavar="AGREEMENT=CONVENTION",
            help=f"the convention {side.upper()} play for an agreement, e.g. signals=upside-down;"
            " each agreement's default when not given",
        )
    p.set_defaults(fn=cmd_play)

    ed = sub.add_parser("editor", help="install .play syntax highlighting into an editor")
    ed_sub = ed.add_subparsers(dest="editor_cmd", required=True)
    for name, fn, text in (
        ("install", cmd_editor_install, "link (or --copy) the extension into the editor"),
        ("uninstall", cmd_editor_uninstall, "remove the extension from the editor"),
    ):
        e = ed_sub.add_parser(name, help=text)
        e.add_argument("--editor", choices=sorted(editor.EDITOR_DIRS), default="vscode")
        e.add_argument("--extensions-dir", type=Path, help="override the extensions directory")
        if name == "install":
            e.add_argument("--copy", action="store_true", help="copy instead of symlinking")
        e.set_defaults(fn=fn)

    args = ap.parse_args(argv)
    try:
        return args.fn(args)
    except (SourceError, LoadError) as exc:
        print(exc.render() if isinstance(exc, SourceError) else f"error: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
