"""What the commands share: reading a team from the command line."""

from __future__ import annotations

import argparse
from dataclasses import replace

from bridgesim.core.library import Team

#: The help for `--double-dummy`.
DD = "this team sees every card and plays perfectly (name it by its system alone); repeatable"


def team(text: str) -> Team:
    """`system/strategy`, or a system alone for a team that plays double dummy
    or only bids."""
    system, sep, strategy = text.partition("/")
    if not system or (sep and not strategy):
        raise argparse.ArgumentTypeError(f"a team is system/strategy, e.g. sayc/basic: {text!r}")
    return Team(system, strategy or None)


def double_dummy(t: Team, enabled: bool) -> Team:
    """`t`, playing double dummy when `enabled`."""
    if enabled and t.strategy:
        raise argparse.ArgumentTypeError(f"{t} plays by a strategy, so it cannot be double dummy")
    return replace(t, double_dummy=enabled)
