"""`Doubled`: whether a contract stands undoubled, doubled or redoubled."""

from __future__ import annotations

from enum import IntEnum


class Doubled(IntEnum):
    """Equal to its count of doublings, 0 to 2: a score multiplies by `2**d`."""

    UNDOUBLED = 0
    DOUBLED = 1
    REDOUBLED = 2
