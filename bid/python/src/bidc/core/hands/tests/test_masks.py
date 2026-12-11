"""The hand universe: every class a real hand belongs to, and no other."""

from __future__ import annotations

from bidc.core.hands.masks import n_classes, n_shapes, universe
from bidc.core.hands.models import HandClass
from bridgetypes.by_suit import BySuit

# --- the universe ---------------------------------------------------------


def test_universe_size():
    """560 shapes, and 93,692 (shape, hcp, aces, kings) classes a real hand has."""
    assert n_shapes() == 560
    assert n_classes() == 93_692


def test_universe_holds_only_real_hands():
    """Every class has some deal behind it, and nothing a deal can be is missing."""

    seen = set(universe())
    # 13 clubs hold at most the four top honours.
    assert all(hc.hcp <= 10 for hc in seen if hc.shape == (13, 0, 0, 0))
    # Four aces need four suits.
    assert not any(hc.aces == 4 and 0 in hc.shape for hc in seen)
    # Aces and kings are part of the HCP, not extra.
    assert all(4 * hc.aces + 3 * hc.kings <= hc.hcp for hc in seen)
    # A 4-3-3-3 with all the aces and kings and nothing else.
    assert HandClass(BySuit(3, 3, 3, 4), 28, 4, 4) in seen
    assert HandClass(BySuit(3, 3, 3, 4), 29, 4, 4) in seen  # and a jack
