"""Forces: the obligation a call places on partner, and the words a rule
writes them with (`forcing`, `gf`, ...)."""

from __future__ import annotations

from enum import StrEnum


class Force(StrEnum):
    """The obligation partner's last call placed on us."""

    NONE = "none"
    INVITATIONAL = "invitational"
    FORCING = "forcing"  # must bid again
    GAME_FORCING = "game-forcing"  # must reach game
    SIGNOFF = "signoff"  # pass unless exceptional
    ASKING = "asking"  # a convention expects a specific answer


#: The words a rule's `forcing` line may use.
FORCE_WORDS = {
    "none": Force.NONE,
    "invitational": Force.INVITATIONAL,
    "invite": Force.INVITATIONAL,
    "forcing": Force.FORCING,
    "game-forcing": Force.GAME_FORCING,
    "gf": Force.GAME_FORCING,
    "signoff": Force.SIGNOFF,
    "asking": Force.ASKING,
}
