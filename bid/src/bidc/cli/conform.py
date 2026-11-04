"""`bidc conform`: run systems' conformance cases (`bidc.conform`)."""

from __future__ import annotations

from bidc.conform import run_system
from bidc.core.lang.sources import discover_systems

from .common import one_system, palette


def cmd_conform(args) -> int:
    """Run a system's conformance cases. Fails on any case that is neither
    passing nor marked `known`, and on a `known` case that now passes."""

    red, yel, dim, bold, off = palette(not args.no_colour)
    systems = [one_system(args)] if getattr(args, "system", None) else discover_systems(args.src)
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
