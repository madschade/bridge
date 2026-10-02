"""`bidc` — the command line.

    bidc check              compile and report; non-zero exit on any error
    bidc build              compile and write artifacts to out/<system>/
    bidc export --to <dir>  write one system's artifacts where a consumer reads
    bidc explain <auction>  show what the system says at one position
    bidc stats              size and shape of the compiled graph
    bidc editor install     .bid syntax highlighting for VS Code (or --editor cursor, ...)

`check` is the gate. Every proof obligation in the language is enforced there,
so a green `check` means: every reachable position has a rule, every `cover` is
total, every `else` is exactly its siblings' complement, and no node promises
something its own seat has already denied.
"""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

from .decl import Program, parse_program
from .emit import OPPONENT, SYSTEM, fmt_bytes, write_all
from .expand import Graph
from .lines import SourceError, read_file

ROOT = Path(__file__).resolve().parents[2]
#: One directory per bidding system: `systems/<id>/*.bid`. The app's
#: `systems/` registry already expects several (Precision, 2-over-1), so the
#: source is laid out the same way and each compiles to its own `out/<id>/`.
DEFAULT_SRC = ROOT / "systems"
DEFAULT_OUT = ROOT / "out"

RED, YEL, DIM, BOLD, OFF = "\033[31m", "\033[33m", "\033[2m", "\033[1m", "\033[0m"

#: What `export` writes. Used to warn before overwriting a consumer's directory.
EXPORTED_FILES = frozenset({"bids.json", "bids.db", "graph.json"})


def _colour(enabled: bool):
    if enabled:
        return RED, YEL, DIM, BOLD, OFF
    return "", "", "", "", ""


def discover_systems(src: Path) -> list[Path]:
    """Every `systems/<id>/` holding at least one `.bid` file.

    A single directory of `.bid` files is also accepted, so `--src` can point
    straight at one system.
    """
    if not src.exists():
        raise SourceError(None, f"no source directory at {src}")
    if any(src.glob("*.bid")):
        return [src]
    found = sorted(d for d in src.iterdir() if d.is_dir() and any(d.glob("*.bid")))
    if not found:
        raise SourceError(
            None,
            f"no .bid files under {src}",
            "expected systems/<id>/*.bid",
        )
    return found


def read_sources(src_dir: Path) -> tuple[Program, list[Path]]:
    files = sorted(src_dir.rglob("*.bid"))
    if not files:
        raise SourceError(None, f"no .bid files under {src_dir}")
    forests = [read_file(f, src_dir) for f in files]
    program = parse_program(forests)
    # The directory name is the system's identity — it is what `out/<id>/` and
    # the app's registry key off — so a mismatch is a mistake worth catching.
    if program.system_id != src_dir.name:
        raise SourceError(
            None,
            f"{src_dir}/ declares `system {program.system_id}` but sits in a "
            f"directory named {src_dir.name!r}",
            "rename the directory, or change the `system` declaration to match",
        )
    return program, files


def build_expander(src_dir: Path):
    """Compile one system, keeping the expander."""
    from .expand import Expander

    program, _ = read_sources(src_dir)
    ex = Expander(program)
    ex.run()
    return program, ex


def build(src_dir: Path, *, colour: bool = True) -> tuple[Program, Graph]:
    program, ex = build_expander(src_dir)
    return program, ex.graph


def report(graph: Graph, *, colour: bool = True, limit: int = 25) -> int:
    red, yel, dim, bold, off = _colour(colour)
    errors, warnings = graph.errors, graph.warnings
    infos = [d for d in graph.diagnostics if d.level == "info"]

    for d in errors[:limit]:
        print(f"{red}{d.render()}{off}\n")
    if len(errors) > limit:
        print(f"{dim}… and {len(errors) - limit} more errors{off}\n")
    for d in warnings[:limit]:
        print(f"{yel}{d.render()}{off}\n")
    if len(warnings) > limit:
        print(f"{dim}… and {len(warnings) - limit} more warnings{off}\n")
    for d in infos:
        print(f"{dim}{d.render()}{off}\n")

    counts = graph.counts()
    print(
        f"{bold}{len(graph.nodes)}{off} distinct nodes "
        f"({counts[SYSTEM]} system, {counts['opponent']} opponent) · "
        f"{graph.reused} shared subtrees"
    )
    status = f"{red}FAIL{off}" if errors else f"\033[32mPASS{off}" if colour else "PASS"
    print(f"{status}  {len(errors)} error(s), {len(warnings)} warning(s)")
    return 1 if errors else 0


def _label(src: Path, many: bool, colour: bool) -> None:
    if many:
        _, _, _, bold, off = _colour(colour)
        print(f"{bold}── {src.name}{off}")


def cmd_check(args) -> int:
    systems = discover_systems(args.src)
    code = 0
    for src in systems:
        _label(src, len(systems) > 1, not args.no_colour)
        program, graph = build(src)
        code |= report(graph, colour=not args.no_colour)
        if args.strict and graph.warnings:
            print("strict: warnings are errors")
            code |= 1
        if len(systems) > 1:
            print()
    return code


def cmd_build(args) -> int:
    systems = discover_systems(args.src)
    code = 0
    for src in systems:
        _label(src, len(systems) > 1, not args.no_colour)
        program, graph = build(src)
        failed = report(graph, colour=not args.no_colour)
        code |= failed
        if failed and not args.force:
            print("\nnot writing artifacts (compile errors). --force to write anyway.")
            continue
        # One directory per system, named by its id, so the app can import
        # `bidding/out/<id>/bids.json` and the registry key matches.
        out = args.out / program.system_id
        stats = write_all(
            graph,
            program,
            out,
            flat=not args.no_flat,
            db=not args.no_db,
            cap=args.cap,
        )
        rel = out.relative_to(ROOT) if out.is_relative_to(ROOT) else out
        print(f"\nwrote {rel}/graph.json        {fmt_bytes(stats.bytes_graph)}")
        if not args.no_flat:
            note = f" (capped at {stats.flat_truncated_at})" if stats.flat_truncated_at else ""
            print(
                f"wrote {rel}/bids.json         {fmt_bytes(stats.bytes_flat)}  "
                f"{stats.flat_rows} rows{note}"
            )
            if not args.no_db:
                print(
                    f"wrote {rel}/bids.db           "
                    f"{fmt_bytes(stats.bytes_db)}  {stats.db_rows} rows"
                )
        print(f"wrote {rel}/conventions.json")
        if len(systems) > 1:
            print()
    return code


def _one_system(args) -> Path:
    """The system `explain` and `stats` act on."""
    systems = discover_systems(args.src)
    if getattr(args, "system", None):
        for s in systems:
            if s.name == args.system:
                return s
        names = ", ".join(s.name for s in systems)
        raise SourceError(None, f"no system named {args.system!r}", f"have: {names}")
    if len(systems) > 1:
        names = ", ".join(s.name for s in systems)
        raise SourceError(None, "several systems available", f"pass --system <id>; have: {names}")
    return systems[0]


def cmd_export(args) -> int:
    """Write one system's artifacts into a directory a consumer owns.

    Separate from `build` because the destination is someone else's tree: the
    website reads `bids.json` and `bids.db` from its own data directory, and that
    path has nothing to do with where this compiler happens to live. Keeping it a
    flag means moving this project to its own repo changes nothing on either
    side — the website keeps calling `bidc export --to <its own dir>`.

    Refuses to write anything if the system does not compile, since a
    half-updated data directory is worse than a stale one.
    """
    src = _one_system(args)
    program, graph = build(src)
    code = report(graph, colour=not args.no_colour)
    if code and not args.force:
        print("\nnot exporting (compile errors). --force to export anyway.")
        return code

    dest = args.to.resolve()
    if not dest.exists():
        if not args.create:
            raise SourceError(
                None,
                f"{dest} does not exist",
                "create it, or pass --create",
            )
        dest.mkdir(parents=True)

    existing = sorted(f.name for f in dest.iterdir() if f.name in EXPORTED_FILES)
    if existing and not args.force and not args.yes:
        print(f"\n{dest} already holds: {', '.join(existing)}")
        print("pass --yes to overwrite (the files are derived; keep the source in git)")
        return 1

    stats = write_all(graph, program, dest, flat=True, db=not args.no_db, cap=args.cap)
    print(f"\nexported {program.system_id} to {dest}")
    print(f"  bids.json   {fmt_bytes(stats.bytes_flat)}  {stats.flat_rows} rows")
    if not args.no_db:
        print(f"  bids.db     {fmt_bytes(stats.bytes_db)}  {stats.db_rows} rows")
    print(f"  graph.json  {fmt_bytes(stats.bytes_graph)}")
    return code


def cmd_explain(args) -> int:
    """Walk the graph to one position and show what the system says there."""
    from .calls import parse_path

    program, graph = build(_one_system(args))
    target = args.auction.replace("-", "/").upper().replace("NT", "N")
    want = parse_path(target) if target else None

    level = graph.roots
    trail: list[int] = []
    if want:
        for call in want.calls:
            match = next((i for i in level if graph.nodes[i].call == call), None)
            if match is None:
                print(f"{target}: not a call this system makes here.")
                return 1
            trail.append(match)
            level = graph.nodes[match].children

    if trail:
        n = graph.nodes[trail[-1]]
        print(f"{BOLD}{target}{OFF}  {n.display}")
        if n.when.terms and not n.when.is_any():
            print(f"  when        {n.when}")
        for text in n.promises:
            print(f"  shows       {text}")
        for text in n.denies:
            print(f"  denies      {text}")
        if n.why:
            print(f"  why         {n.why}")
        if n.convention:
            print(f"  convention  {n.convention}")
        print()

    if not level:
        # "No children" and "the auction ended" are different facts, and printing
        # the second for the first is the diagnostic lying: it dresses a hole in
        # the system up as a legitimate stopping point, which is exactly the
        # defect the placeholder `pass` rows used to cause in the data.
        if want is not None and want.finished:
            print(f"{DIM}the auction ends here{OFF}")
        else:
            print(f"{YEL}no rule describes this position{OFF}")
            print(
                f"{DIM}the auction cannot legitimately end here, so this is a gap — "
                f"`bidc check` lists it with the situation to write{OFF}"
            )
        return 0

    print(f"{BOLD}next calls{OFF} ({len(level)}):")
    for i in level:
        n = graph.nodes[i]
        # An opponent's call is marked, since we model no rule for their hand.
        mark = "·" if n.kind == OPPONENT else " "
        head = f"  {mark} {n.call.segment:3s} {n.display:22s}"
        print(f"{head} {n.when}" if not n.when.is_any() else head.rstrip())
    return 0


def path_totals(graph: Graph) -> dict[str, int]:
    """Root-to-leaf totals over the DAG, without materialising the expansion.

    Counted on the DAG rather than on `bids.json` for two reasons: the flat file
    is capped, so a measurement taken from it would change when the cap did, and
    a shared node is reached by many paths — each leaf has to be weighted by how
    many ways there are to arrive at it, which is what makes these numbers
    answer "how many auctions does the system see through to the end".

    Whether a leaf is finished is a property of the node, not of the path that
    reached it: `State.key()` includes the trailing-pass count, so every path
    arriving at one leaf has the same one.
    """
    from .calls import parse_path

    nodes = graph.nodes
    seen_nodes: dict[int, int] = {}
    seen_leaves: dict[int, int] = {}
    seen_done: dict[int, int] = {}

    def walk(i: int) -> tuple[int, int, int]:
        """(nodes, leaves, finished leaves) in the subtree rooted here."""
        if i in seen_nodes:
            return seen_nodes[i], seen_leaves[i], seen_done[i]
        kids = nodes[i].children
        if not kids:
            total, leaves = 1, 1
            done = 1 if parse_path(nodes[i].sample_path).finished else 0
        else:
            total, leaves, done = 1, 0, 0
            for c in kids:
                t, lv, dn = walk(c)
                total += t
                leaves += lv
                done += dn
        seen_nodes[i], seen_leaves[i], seen_done[i] = total, leaves, done
        return total, leaves, done

    positions = paths = finished = 0
    for r in graph.roots:
        t, lv, dn = walk(r)
        positions += t
        paths += lv
        finished += dn
    return {
        "positions": positions,
        "paths": paths,
        "finished": finished,
        "gaps": paths - finished,
    }


def cmd_stats(args) -> int:
    program, graph = build(_one_system(args))
    counts = graph.counts()
    depths: dict[int, int] = {}
    for n in graph.nodes.values():
        d = n.sample_path.count("/") + 1
        depths[d] = depths.get(d, 0) + 1
    print(f"system        {program.system_id} — {program.system_name}")
    print(f"distinct      {len(graph.nodes)}")
    for k, v in counts.items():
        print(f"  {k:<11} {v}")
    print(f"shared        {graph.reused} subtree reuses")
    print(f"roots         {len(graph.roots)}")
    print("depth         " + " ".join(f"{d}:{c}" for d, c in sorted(depths.items())))

    # Completeness. Distinct from the gap count in `check`: that counts positions
    # with no rule, which says how much is left to write. This says how much of
    # the system plays through — what share of the auctions it can start it can
    # also finish. The two move in opposite directions, because writing a chapter
    # opens more frontier than it closes.
    t = path_totals(graph)
    pct = (100 * t["finished"] / t["paths"]) if t["paths"] else 0.0
    print()
    print(f"positions     {t['positions']} (path-expanded; {len(graph.nodes)} distinct)")
    print(f"auctions      {t['paths']} root-to-leaf")
    print(f"  finished    {t['finished']}  ({pct:.1f}%) reach a legal end")
    print(f"  stop short  {t['gaps']}  ({100 - pct:.1f}%) hit a position with no rule")
    return 0


#: The syntax-highlighting extension for `.bid` files.
EDITOR_EXT = ROOT / "editors" / "vscode"

#: Where each VS Code-family editor loads unpacked extensions from. The same
#: relative path under the home directory on macOS, Linux and Windows.
EDITOR_DIRS = {
    "vscode": Path(".vscode") / "extensions",
    "insiders": Path(".vscode-insiders") / "extensions",
    "cursor": Path(".cursor") / "extensions",
    "vscodium": Path(".vscode-oss") / "extensions",
}


def _extension_target(args) -> Path:
    """`<extensions dir>/<publisher>.<name>-<version>`, the folder name VS Code expects."""
    import json

    meta = json.loads((EDITOR_EXT / "package.json").read_text(encoding="utf-8"))
    base = args.extensions_dir or Path.home() / EDITOR_DIRS[args.editor]
    return base / f"{meta['publisher']}.{meta['name']}-{meta['version']}"


def _is_ours(path: Path) -> bool:
    """A link to this checkout, or a copy of it. Anything else is left alone."""
    if path.is_symlink():
        return path.resolve() == EDITOR_EXT.resolve()
    return path.is_dir() and (path / "syntaxes" / "bid.tmLanguage.json").exists()


def cmd_editor_install(args) -> int:
    """Install `.bid` highlighting into a VS Code-family editor.

    Symlinks by default, so grammar edits in `editors/vscode/` show up on the
    next window reload. `--copy` installs a snapshot instead, for when the
    checkout may move or symlinks are unavailable (Windows without developer
    mode).
    """
    import shutil

    target = _extension_target(args)
    if not target.parent.exists():
        raise SourceError(
            None,
            f"{target.parent} does not exist",
            f"is {args.editor} installed? pass --editor or --extensions-dir",
        )
    if target.exists() or target.is_symlink():
        if not _is_ours(target):
            raise SourceError(None, f"{target} exists and is not this extension; leaving it")
        if target.is_symlink():
            target.unlink()
        else:
            shutil.rmtree(target)

    if args.copy:
        shutil.copytree(EDITOR_EXT, target)
        how = "copied"
    else:
        target.symlink_to(EDITOR_EXT, target_is_directory=True)
        how = "linked"
    print(f"{how} {target}\n  -> {EDITOR_EXT}")
    print("reload the editor window (Developer: Reload Window) to pick it up")
    return 0


def cmd_editor_uninstall(args) -> int:
    import shutil

    target = _extension_target(args)
    if not (target.exists() or target.is_symlink()):
        print(f"not installed: {target}")
        return 0
    if not _is_ours(target):
        raise SourceError(None, f"{target} is not this extension; leaving it")
    if target.is_symlink():
        target.unlink()
    else:
        shutil.rmtree(target)
    print(f"removed {target}")
    return 0


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="bidc", description="compile a bridge bidding system")
    ap.add_argument("--src", type=Path, default=DEFAULT_SRC, help="source directory")
    ap.add_argument("--no-colour", action="store_true")
    sub = ap.add_subparsers(dest="cmd", required=True)

    c = sub.add_parser("check", help="compile and report; non-zero exit on error")
    c.add_argument("--strict", action="store_true", help="treat warnings as errors")
    c.set_defaults(fn=cmd_check)

    b = sub.add_parser("build", help="compile and write artifacts")
    b.add_argument("--out", type=Path, default=DEFAULT_OUT)
    b.add_argument("--no-flat", action="store_true", help="skip the flat bids.json")
    b.add_argument("--no-db", action="store_true", help="skip the SQLite mirror")
    b.add_argument("--cap", type=int, default=400_000, help="max flat rows")
    b.add_argument("--force", action="store_true", help="write even with errors")
    b.set_defaults(fn=cmd_build)

    e = sub.add_parser("explain", help="show what the system says at one position")
    e.add_argument("auction", nargs="?", default="", help="e.g. 1H-P-1S or 1H/P/1S")
    e.set_defaults(fn=cmd_explain)

    x = sub.add_parser("export", help="write a system's artifacts into a consumer's directory")
    x.add_argument("--to", type=Path, required=True, help="destination directory")
    x.add_argument("--system", help="which system, when several are present")
    x.add_argument("--no-db", action="store_true", help="skip the SQLite mirror")
    x.add_argument("--cap", type=int, default=400_000, help="max flat rows")
    x.add_argument("--create", action="store_true", help="create the directory")
    x.add_argument("-y", "--yes", action="store_true", help="overwrite existing files")
    x.add_argument("--force", action="store_true", help="export even with errors")
    x.set_defaults(fn=cmd_export)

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
    try:
        return args.fn(args)
    except SourceError as exc:
        print(exc.render(), file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
