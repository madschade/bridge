"""Filling in a rule's placeholders: `{M}` with what `M` is bound to.

A ladder's parameters and a situation's captured variables (`... as M`) are
bound this way, in the text of every rule, before the text is parsed.
"""

from __future__ import annotations

from bridgetypes.suits import Suit


def subst(text: str, bindings: dict[str, str]) -> str:
    """Replace `{M}` with its binding, `{M:name}` with the suit's name and
    `{M:sym}` with its symbol.

    An unknown placeholder is left alone, so a nested binding can fill it in
    later.
    """
    if not text or "{" not in text:
        return text
    out = text
    for k, v in bindings.items():
        if v in Suit:
            out = out.replace("{" + k + ":name}", Suit(v).word)
            out = out.replace("{" + k + ":sym}", Suit(v).symbol)
        out = out.replace("{" + k + "}", v)
    return out
