"""`playc` — the command line. Each command is described by its argparse help,
and lives in the module of its name."""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

from playc.core.cards import SEATS
from playc.core.lines import SourceError
from playc.runtime.bot import LoadError

from .build import cmd_build
from .check import cmd_check
from .common import DEFAULT_OUT, DEFAULT_SRC
from .conform import cmd_conform
from .editor import EDITOR_DIRS, cmd_editor_install, cmd_editor_uninstall
from .play import cmd_play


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
        e.add_argument("--editor", choices=sorted(EDITOR_DIRS), default="vscode")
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
