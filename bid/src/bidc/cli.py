"""`bidc` — the command line. Each command is described by its argparse help."""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path

from .decl import Program, parse_program
from .emit import OPPONENT, SYSTEM, FlatRows, fmt_bytes, write_all
from .expand import Expander, Graph
from .lines import Node, SourceError, read_file
from .web import FILES as WEB_FILES
from .web import write_web

ROOT = Path(__file__).resolve().parents[2]
#: One directory per bidding system, `systems/<id>/*.bid`, each compiled to its
#: own `out/<id>/`.
DEFAULT_SRC = ROOT / "systems"
DEFAULT_OUT = ROOT / "out"

RED, YEL, DIM, BOLD, OFF = "\033[31m", "\033[33m", "\033[2m", "\033[1m", "\033[0m"

#: What `export --all` writes beside the systems' directories: their ids, names
#: and summaries, for a consumer to list them without reading a graph.
SYSTEMS_INDEX = "systems.json"

#: What `export` writes. Used to warn before overwriting a consumer's directory.
EXPORTED_FILES = frozenset({"bids.json", "bids.db", "graph.json", SYSTEMS_INDEX, *WEB_FILES})

#: Beside an export: the fingerprint of everything it was built from. An export
#: whose fingerprint matches, with its files in place, is up to date.
FINGERPRINT = ".bidc-fingerprint"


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
    modules = _read_imports(forests, src_dir)
    files += [path for path, _ in modules]
    program = parse_program(forests + [forest for _, forest in modules])
    # The directory name is the system's identity — `out/<id>/` is keyed off
    # it — so a mismatch is a mistake worth catching.
    if program.system_id != src_dir.name:
        raise SourceError(
            None,
            f"{src_dir}/ declares `system {program.system_id}` but sits in a "
            f"directory named {src_dir.name!r}",
            "rename the directory, or change the `system` declaration to match",
        )
    return program, files


def _conventions_dir(src_dir: Path) -> Path | None:
    """The nearest `conventions/` directory above a system: `bid/conventions/`
    for `bid/systems/<id>/`."""
    for parent in src_dir.resolve().parents:
        if (parent / "conventions").is_dir():
            return parent / "conventions"
    return None


def _read_imports(forests: list[list[Node]], src_dir: Path) -> list[tuple[Path, list[Node]]]:
    """Every module the system imports, directly or through another module,
    each read once. `import stayman` reads `conventions/stayman.bid`."""
    found: dict[str, tuple[Path, list[Node]]] = {}
    root = _conventions_dir(src_dir)

    def visit(forest: list[Node], chain: tuple[str, ...]) -> None:
        for node in forest:
            if node.head != "import":
                continue
            for name in (n.strip() for n in node.rest.split(",")):
                if not name:
                    raise node.error("`import` needs a module name", "e.g. import stayman")
                if name in chain:
                    cycle = " -> ".join((*chain[chain.index(name) :], name))
                    raise node.error(f"import cycle: {cycle}")
                if name in found:
                    continue
                path = root / f"{name}.bid" if root else None
                if path is None or not path.is_file():
                    have = sorted(p.stem for p in root.glob("*.bid")) if root else []
                    raise node.error(
                        f"no module named {name!r}",
                        f"modules are conventions/<name>.bid; have: {', '.join(have) or 'none'}",
                    )
                module = read_file(path, root.parent)
                for decl in module:
                    if decl.head == "system":
                        raise decl.error(
                            "a module cannot declare a system",
                            "the importing system's own files carry `system`",
                        )
                found[name] = (path, module)
                visit(module, (*chain, name))

    for forest in forests:
        visit(forest, ())
    return list(found.values())


#: Worker processes for a compile; None means one per CPU. Set by `--jobs`.
JOBS: int | None = None


def build_expander(src_dir: Path):
    """Compile one system, keeping the expander: one worker per opening, unless
    `--jobs 1` asks for a single process."""
    from .expand import Expander
    from .parallel import compile_parallel

    program, _ = read_sources(src_dir)
    if JOBS == 1:
        ex = Expander(program)
        ex.run()
        return program, ex
    return program, compile_parallel(src_dir, program, JOBS)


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
        _program, graph = build(src)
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
    """Write one system's artifacts into a directory a consumer owns, or with
    `--all` every system's, each into `<dir>/<id>/`, beside a `systems.json`
    that lists them.

    Separate from `build` because the destination is someone else's tree, and
    that path has nothing to do with where this compiler lives.

    Refuses to write a system that does not compile, since a half-updated data
    directory is worse than a stale one. With `--all`, `systems.json` is written
    only when every system exported, so it never lists one that is missing.
    """
    root = _export_root(args.to.resolve(), args.create)
    if not args.all:
        src = _one_system(args)
        if not _may_overwrite(root, args):
            return 1
        return _export(src, root, args)[0]

    if args.system:
        raise SourceError(None, "--all and --system are exclusive", "pass one of them")
    systems = discover_systems(args.src)
    if not all(_may_overwrite(d, args) for d in [root, *(root / s.name for s in systems)]):
        return 1
    worst, index = 0, []
    for src in systems:
        _label(src, True, not args.no_colour)
        code, program = _export(src, root / src.name, args)
        worst = max(worst, code)
        if program is not None:
            index.append(
                {
                    "id": program.system_id,
                    "name": program.system_name,
                    "summary": program.system_summary,
                }
            )
    if len(index) < len(systems):
        print(f"\nnot writing {root / SYSTEMS_INDEX}: not every system exported")
        return worst or 1
    (root / SYSTEMS_INDEX).write_text(json.dumps(index, indent=2) + "\n", encoding="utf-8")
    print(f"\nwrote {root / SYSTEMS_INDEX}  {len(index)} systems")
    return worst


def _export_root(dest: Path, create: bool) -> Path:
    if not dest.exists():
        if not create:
            raise SourceError(None, f"{dest} does not exist", "create it, or pass --create")
        dest.mkdir(parents=True)
    return dest


def _may_overwrite(dest: Path, args) -> bool:
    """Whether `dest` holds no exported files, or the user agreed to replace them."""
    existing = (
        sorted(f.name for f in dest.iterdir() if f.name in EXPORTED_FILES) if dest.is_dir() else []
    )
    if existing and not args.force and not args.yes:
        print(f"{dest} already holds: {', '.join(existing)}")
        print("pass --yes to overwrite (the files are derived; keep the source in git)")
        return False
    return True


def _fingerprint(src: Path, files: list[Path], args) -> str:
    """A hash of everything an export is made from: every source file the
    system reads (its own and each convention it imports), the compiler's own
    code, and the options that shape the output. The compiler is included so a
    change to it is never mistaken for an export that is still current."""
    h = hashlib.sha256()
    for f in sorted(Path(__file__).parent.glob("*.py")):
        h.update(f"compiler {f.name}\n".encode() + f.read_bytes())
    root = src.resolve().parents[1]
    for f in sorted({f.resolve() for f in files}):
        name = f.relative_to(root) if f.is_relative_to(root) else f
        h.update(f"source {name}\n".encode() + f.read_bytes())
    options = {"db": not args.no_db, "cap": args.cap, "web": args.web}
    h.update(json.dumps(options, sort_keys=True).encode())
    return h.hexdigest()


def _export(src: Path, dest: Path, args) -> tuple[int, Program | None]:
    """Compile one system and write it to `dest`: the exit code, and the program
    when it was written — or when what is there is already current.

    The fingerprint (`FINGERPRINT`) is written only after a clean export, and
    removed before a new one is written, so an interrupted or forced export is
    never taken for a current one."""
    program, files = read_sources(src)
    fingerprint = _fingerprint(src, files, args)
    marker = dest / FINGERPRINT
    if args.web:
        wanted = sorted(WEB_FILES)
    else:
        wanted = ["bids.json", "graph.json", *([] if args.no_db else ["bids.db"])]
    if (
        not args.rebuild
        and marker.is_file()
        and marker.read_text().strip() == fingerprint
        and all((dest / name).exists() for name in wanted)
    ):
        print(
            f"{program.system_id}: up to date in {dest} (sources and compiler unchanged); "
            "--rebuild to export anyway"
        )
        return 0, program

    program, graph = build(src)
    code = report(graph, colour=not args.no_colour)
    if code and not args.force:
        print(f"\nnot exporting {src.name} (compile errors). --force to export anyway.")
        return code, None

    marker.unlink(missing_ok=True)
    if args.web:
        web = write_web(FlatRows(graph, args.cap), dest, f"bidc:{fingerprint}")
        if code == 0:
            marker.write_text(fingerprint + "\n")
        print(f"\nexported {program.system_id} to {dest} (web)")
        print(f"  meanings.json  {fmt_bytes(web.bytes_meanings)}  {web.meanings} meanings")
        print(
            f"  nodes/         {fmt_bytes(web.bytes_nodes)}  {web.shards} files, {web.nodes} nodes"
        )
        print(f"  version        {web.version}")
        return code, program

    stats = write_all(graph, program, dest, flat=True, db=not args.no_db, cap=args.cap)
    if code == 0:
        marker.write_text(fingerprint + "\n")
    print(f"\nexported {program.system_id} to {dest}")
    print(f"  bids.json   {fmt_bytes(stats.bytes_flat)}  {stats.flat_rows} rows")
    if not args.no_db:
        print(f"  bids.db     {fmt_bytes(stats.bytes_db)}  {stats.db_rows} rows")
    print(f"  graph.json  {fmt_bytes(stats.bytes_graph)}")
    return code, program


def cmd_explain(args) -> int:
    """Walk the graph to one position and show what the system says there."""
    from .calls import parse_path

    target = args.auction.replace("-", "/").upper().replace("NT", "N")
    want = parse_path(target) if target else None

    # Only the path and the position at its end are compiled, not the system:
    # the auction is the job's prefix, and a zero budget hands every position
    # below the target to a job that is never run.
    program, _ = read_sources(_one_system(args))
    ex = Expander(program)
    if want:
        ex.prefix = tuple(c.segment for c in want.calls)
        ex.budget = 0
    else:
        ex.no_recurse = True
    ex.expand_root()
    graph = ex.graph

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
        # "No children" and "the auction ended" are different facts. Printing the
        # second for the first would dress a hole in the system up as a
        # legitimate stopping point.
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
    situations = {graph.nodes[i].situation_loc for i in level} - {""}
    for loc in sorted(situations):
        print(f"{DIM}situation   {loc}{OFF}")
    return 0


def path_totals(graph: Graph) -> dict[str, int]:
    """Root-to-leaf totals over the DAG, without materialising the expansion.

    Counted on the DAG rather than on `bids.json` for two reasons: the flat file
    can be capped, so a measurement taken from it would change with the cap, and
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
            # A pass before anyone opens is resolved too: the next seat is at
            # the root again.
            a = parse_path(nodes[i].sample_path)
            done = 1 if a.finished or a.only_passes else 0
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
    print(f"  finished    {t['finished']}  ({pct:.1f}%) reach a legal end (or the root again)")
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


def cmd_conform(args) -> int:
    """Run a system's conformance cases. Fails on any case that is neither
    passing nor marked `known`, and on a `known` case that now passes."""
    from .conform import run_system

    red, yel, dim, bold, off = _colour(not args.no_colour)
    systems = [_one_system(args)] if getattr(args, "system", None) else discover_systems(args.src)
    bad = 0
    for system in systems:
        outcomes = run_system(system)
        if not outcomes:
            print(f"{dim}{system.name}: no conformance cases{off}")
            continue
        passed = [o for o in outcomes if o.passed and not o.case.known]
        known = [o for o in outcomes if not o.passed and o.case.known]
        fixed = [o for o in outcomes if o.passed and o.case.known]
        failed = [o for o in outcomes if not o.passed and not o.case.known]
        for o in failed:
            print(f"{red}FAIL{off}  {o.case.loc}  {o.case.title}")
            for f in o.failures:
                print(f"        {f}")
        for o in known:
            print(f"{yel}KNOWN{off} {o.case.loc}  {o.case.title}  ({o.case.known})")
        for o in fixed:
            print(f"{yel}FIXED{off} {o.case.loc}  {o.case.title}: passes — remove its `known`")
        if args.verbose:
            for o in passed:
                print(f"{dim}ok    {o.case.loc}  {o.case.title}{off}")
        print(
            f"{bold}{system.name}{off}: {len(passed)} passed, {len(failed)} failed, "
            f"{len(known)} known, {len(fixed)} fixed of {len(outcomes)}"
        )
        # A `known` case that now passes is a stale note: fail until it goes.
        bad += len(failed) + len(fixed)
    return 1 if bad else 0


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
        help="write the static-site format (index.json, meanings.json, nodes/) instead",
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
    global JOBS
    JOBS = args.jobs
    try:
        return args.fn(args)
    except SourceError as exc:
        print(exc.render(), file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
