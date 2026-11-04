"""`bidc check`: compile every system and report."""

from __future__ import annotations

from bidc.core.lang.sources import discover_systems

from .common import build, label, report


def cmd_check(args) -> int:
    systems = discover_systems(args.src)
    code = 0
    for src in systems:
        label(src, len(systems) > 1, not args.no_colour)
        _program, graph = build(src)
        code |= report(graph, colour=not args.no_colour)
        if args.strict and graph.warnings:
            print("strict: warnings are errors")
            code |= 1
        if len(systems) > 1:
            print()
    return code
