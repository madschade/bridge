"""`bidc build`: compile every system and write `out/<id>/`."""

from __future__ import annotations

from bidc.core.lang.sources import discover_systems
from bidc.export.write import write_all

from .common import ROOT, build, fmt_bytes, label, report


def cmd_build(args) -> int:
    systems = discover_systems(args.src)
    code = 0
    for src in systems:
        label(src, len(systems) > 1, not args.no_colour)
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
