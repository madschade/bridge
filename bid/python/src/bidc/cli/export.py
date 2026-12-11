"""`bidc export`: write systems' artifacts into a directory a consumer owns."""

from __future__ import annotations

import hashlib
import json
from dataclasses import asdict, dataclass
from pathlib import Path

from bidc.core.lang.errors import SourceError
from bidc.core.lang.program import Program
from bidc.core.lang.sources import discover_systems, read_sources
from bidc.export.rows import FlatRows
from bidc.export.shards import FILES as SHARD_FILES
from bidc.export.shards import SHARD_SIZE, write_shards
from bidc.export.write import write_all
from bridgetypes.artifacts import SystemHeader

from .common import build, fmt_bytes, label, one_system, report

#: What `export --all` writes beside the systems' directories: their ids, names
#: and summaries, for a consumer to list them without reading a graph.
SYSTEMS_INDEX = "systems.json"

#: What `export` writes. Used to warn before overwriting a consumer's directory.
EXPORTED_FILES = frozenset({"bids.json", "bids.db", "graph.json", SYSTEMS_INDEX, *SHARD_FILES})

#: Beside an export: the fingerprint of everything it was built from. An export
#: whose fingerprint matches, with its files in place, is up to date.
FINGERPRINT = ".bidc-fingerprint"

#: The `bidc` package: every file of it goes into the fingerprint.
PACKAGE = Path(__file__).resolve().parents[1]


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
        src = one_system(args)
        if not _may_overwrite(root, args):
            return 1
        return _export(src, root, args)[0]

    if args.system:
        raise SourceError(None, "--all and --system are exclusive", "pass one of them")
    systems = discover_systems(args.src)
    if not all(_may_overwrite(d, args) for d in [root, *(root / s.name for s in systems)]):
        return 1
    worst = 0
    index: list[SystemHeader] = []
    for src in systems:
        label(src, True, not args.no_colour)
        code, program = _export(src, root / src.name, args)
        worst = max(worst, code)
        if program is not None:
            index.append(
                SystemHeader(
                    id=program.system_id,
                    name=program.system_name,
                    summary=program.system_summary,
                )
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


@dataclass(frozen=True, slots=True)
class _Options:
    """The options that shape an export, as its fingerprint counts them."""

    db: bool
    cap: int | None
    web: bool


def _fingerprint(src: Path, files: list[Path], args) -> str:
    """A hash of everything an export is made from: every source file the
    system reads (its own and each convention it imports), the compiler's own
    code, and the options that shape the output. The compiler is included so a
    change to it is never mistaken for an export that is still current."""
    h = hashlib.sha256()
    for f in sorted(PACKAGE.rglob("*.py")):
        h.update(f"compiler {f.relative_to(PACKAGE)}\n".encode() + f.read_bytes())
    root = src.resolve().parents[1]
    for f in sorted({f.resolve() for f in files}):
        name = f.relative_to(root) if f.is_relative_to(root) else f
        h.update(f"source {name}\n".encode() + f.read_bytes())
    options = _Options(db=not args.no_db, cap=args.cap, web=args.web)
    h.update(json.dumps(asdict(options), sort_keys=True).encode())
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
        wanted = sorted(SHARD_FILES)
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
        size = args.shard_size or SHARD_SIZE
        shards = write_shards(
            FlatRows(graph, args.cap), dest, f"bidc:{fingerprint}", shard_size=size
        )
        if code == 0:
            marker.write_text(fingerprint + "\n")
        print(f"\nexported {program.system_id} to {dest} (web)")
        print(f"  meanings.json  {fmt_bytes(shards.bytes_meanings)}  {shards.meanings} meanings")
        print(
            f"  nodes/         {fmt_bytes(shards.bytes_nodes)}  "
            f"{shards.shards} files, {shards.nodes} nodes"
        )
        print(f"  version        {shards.version}")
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
