"""`bidc explain`: what the system says at one position."""

from __future__ import annotations

from bidc.core.expand import Expander, Job
from bidc.core.graph import Speaker
from bidc.core.lang.sources import read_sources
from bridgetypes.auction import parse_path

from .common import BOLD, DIM, OFF, YEL, one_system


def cmd_explain(args) -> int:
    """Walk the graph to one position and show what the system says there."""

    target = args.auction.replace("-", "/").upper().replace("NT", "N")
    want = parse_path(target) if target else None

    # Only the path and the position at its end are compiled, not the system:
    # the auction is the job's prefix, and a zero budget hands every position
    # below the target to a job that is never run.
    program, _ = read_sources(one_system(args))
    if want:
        job = Job(prefix=tuple(c.segment for c in want.calls), budget=0)
    else:
        job = Job(no_recurse=True)
    ex = Expander(program, job)
    ex.expand_root()
    graph = ex.graph

    level = graph.roots
    trail: list[str] = []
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
        mark = "·" if n.kind is Speaker.OPPONENT else " "
        head = f"  {mark} {n.call.segment:3s} {n.display:22s}"
        print(f"{head} {n.when}" if not n.when.is_any() else head.rstrip())
    situations = {graph.nodes[i].situation_loc for i in level} - {""}
    for loc in sorted(situations):
        print(f"{DIM}situation   {loc}{OFF}")
    return 0
