"""How DDS, the double-dummy solver, numbers suits and strains.

DDS numbers suits spades first: `DDS_SUITS.index(Suit.SPADES)` is 0. Strains
are the suits in that order, then notrump: `DDS_STRAINS.index(Strain.NOTRUMP)`
is 4. Seats are numbered N E S W, the order of `Seat`, and ranks 2 to 14.
"""

from __future__ import annotations

from .suits import Strain, Suit

DDS_SUITS: tuple[Suit, ...] = tuple(reversed(Suit))
DDS_STRAINS: tuple[Strain, ...] = (*(s.strain for s in DDS_SUITS), Strain.NOTRUMP)
