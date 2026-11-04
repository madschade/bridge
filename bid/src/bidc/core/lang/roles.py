"""Roles: who the caller is in the developing auction, and the words a guard
names them with."""

from __future__ import annotations

from enum import StrEnum


class Role(StrEnum):
    """Who the caller is in the developing auction."""

    DEALER = "dealer"  # nobody has bid; we are first to speak
    OPENER = "opener"  # we opened; this is a rebid
    RESPONDER = "responder"  # partner opened
    OVERCALLER = "overcaller"  # they opened; we are coming in
    ADVANCER = "advancer"  # partner overcalled or doubled
    OPPONENT = "opponent"  # not our side's turn


#: The roles a guard may name, by the word it uses.
ROLES = {
    "dealer": Role.DEALER,
    "opener": Role.OPENER,
    "responder": Role.RESPONDER,
    "overcaller": Role.OVERCALLER,
    "advancer": Role.ADVANCER,
}
