"""`bidc` — the command line. Each command is described by its argparse help,
and lives in the module of its name."""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

from bidc.core.lang.errors import SourceError

from . import common
from .build import cmd_build
from .check import cmd_check
from .common import DEFAULT_OUT, DEFAULT_SRC
from .conform import cmd_conform
from .editor import EDITOR_DIRS, cmd_editor_install, cmd_editor_uninstall
from .explain import cmd_explain
from .export import cmd_export
from .runtime import cmd_runtime
from .stats import cmd_stats


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="bidc", description="compile a bridge bidding system")
    ap.add_argument("--src", type=Path, default=DEFAULT_SRC, help="source directory")
    ap.add_argument("--no-colour", action="store_true")
    ap.add_argument(
        "--jobs", type=int, default=None, help="worker processes (default: one per CPU)"
    )
    sub = ap.add_subparsers(dest="cmd", required=True)

    c = sub.add_parser("check", help="compile and report; non-zero exit on error")
    c.add_argument("--strict", action="store_true", help="treat warnings as errors")
    c.set_defaults(fn=cmd_check)

    b = sub.add_parser("build", help="compile and write artifacts")
    b.add_argument("--out", type=Path, default=DEFAULT_OUT)
    b.add_argument("--no-flat", action="store_true", help="skip the flat bids.json")
    b.add_argument("--no-db", action="store_true", help="skip the SQLite mirror")
    b.add_argument("--cap", type=int, default=None, help="max flat rows (default: no cap)")
    b.add_argument("--force", action="store_true", help="write even with errors")
    b.set_defaults(fn=cmd_build)

    e = sub.add_parser("explain", help="show what the system says at one position")
    e.add_argument("auction", nargs="?", default="", help="e.g. 1H-P-1S or 1H/P/1S")
    e.set_defaults(fn=cmd_explain)

    x = sub.add_parser("export", help="write a system's artifacts into a consumer's directory")
    x.add_argument("--to", type=Path, required=True, help="destination directory")
    x.add_argument("--system", help="which system, when several are present")
    x.add_argument(
        "--all", action="store_true", help="every system, each into <dir>/<id>/, plus systems.json"
    )
    x.add_argument("--no-db", action="store_true", help="skip the SQLite mirror")
    x.add_argument(
        "--web",
        action="store_true",
        help="write the sharded format a website reads (index.json, meanings.json, nodes/) instead",
    )
    x.add_argument("--cap", type=int, default=None, help="max flat rows (default: no cap)")
    x.add_argument("--create", action="store_true", help="create the directory")
    x.add_argument("-y", "--yes", action="store_true", help="overwrite existing files")
    x.add_argument("--force", action="store_true", help="export even with errors")
    x.add_argument(
        "--rebuild",
        action="store_true",
        help="export even when the destination is up to date (sources and compiler unchanged)",
    )
    x.set_defaults(fn=cmd_export)

    cf = sub.add_parser(
        "conform", help="check a system against its specification (systems/<id>/conformance)"
    )
    cf.add_argument("--system", help="which system, when several are present")
    cf.add_argument("-v", "--verbose", action="store_true", help="list passing cases too")
    cf.set_defaults(fn=cmd_conform)

    rt = sub.add_parser(
        "runtime",
        help="write the TypeScript bidding runtime and its conformance cases, or --check them",
    )
    rt.add_argument("--out", type=Path, required=True, help="directory for runtime.ts")
    rt.add_argument("--seed", type=int, default=1, help="seed for the conformance cases")
    rt.add_argument(
        "--check",
        action="store_true",
        help="check Python and TypeScript against the cases in --out",
    )
    rt.set_defaults(fn=cmd_runtime)

    s = sub.add_parser("stats", help="size and shape of the compiled graph")
    s.add_argument("--system", help="which system, when several are present")
    s.set_defaults(fn=cmd_stats)

    ed = sub.add_parser("editor", help="install .bid syntax highlighting into an editor")
    ed_sub = ed.add_subparsers(dest="editor_cmd", required=True)
    for name, fn, text in (
        ("install", cmd_editor_install, "link (or --copy) the extension into the editor"),
        ("uninstall", cmd_editor_uninstall, "remove the extension from the editor"),
    ):
        p = ed_sub.add_parser(name, help=text)
        p.add_argument("--editor", choices=sorted(EDITOR_DIRS), default="vscode")
        p.add_argument("--extensions-dir", type=Path, help="override the extensions directory")
        if name == "install":
            p.add_argument("--copy", action="store_true", help="copy instead of symlinking")
        p.set_defaults(fn=fn)

    args = ap.parse_args(argv)
    common.JOBS = args.jobs
    try:
        return args.fn(args)
    except SourceError as exc:
        print(exc.render(), file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
