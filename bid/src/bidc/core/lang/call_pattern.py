"""`CallPattern`: the call a rule makes, as written on its line. Either a fixed
call (`2H`, `pass`, `X`) or `Cheapest`, a bid whose level depends on the
auction (`^H`). `parse_call_pattern` reads one."""

from __future__ import annotations

from dataclasses import dataclass

from bridgetypes.auction import Auction
from bridgetypes.calls import DOUBLE, PASS, REDOUBLE, Bid, Call, parse_call
from bridgetypes.suits import Strain

from .errors import Loc, SourceError


@dataclass(frozen=True, slots=True)
class Fixed:
    """One call, whatever the auction."""

    call: Call

    def at(self, auction: Auction) -> Call:
        return self.call


@dataclass(frozen=True, slots=True)
class Cheapest:
    """`^H`: the cheapest bid in a strain above the standing bid. `^^H` is the
    one a level above that, and so on, a level per extra caret."""

    strain: Strain
    carets: int

    def at(self, auction: Auction) -> Bid | None:
        """The bid, or None past 7NT."""
        standing = auction.last_bid()
        floor = standing[0].rank if standing else -1
        steps = 0
        for level in range(1, 8):
            bid = Bid(level, self.strain)
            if bid.rank > floor:
                if steps == self.carets - 1:
                    return bid
                steps += 1
        return None


type CallPattern = Fixed | Cheapest

_WORDS = {
    "pass": PASS,
    "p": PASS,
    "x": DOUBLE,
    "double": DOUBLE,
    "xx": REDOUBLE,
    "redouble": REDOUBLE,
}


def parse_call_pattern(text: str, loc: Loc | None = None) -> CallPattern:
    """A rule's call, with its placeholders already bound."""
    pat = text.strip()
    if (word := _WORDS.get(pat.lower())) is not None:
        return Fixed(word)
    if pat.startswith("^"):
        carets = len(pat) - len(pat.lstrip("^"))
        strain = pat[carets:].strip().upper().replace("NT", "N")
        if strain not in Strain:
            raise SourceError(
                loc,
                f"not a strain in call pattern {pat!r}",
                f"write ^ followed by one of: {', '.join(Strain)}",
            )
        return Cheapest(Strain(strain), carets)
    if "{" in pat:
        raise SourceError(
            loc,
            f"unbound parameter in call pattern {pat!r}",
            "every {name} must be supplied by the block's arguments",
        )
    try:
        return Fixed(parse_call(pat.upper().replace("NT", "N")))
    except ValueError:
        raise SourceError(
            loc,
            f"not a call pattern: {pat!r}",
            "write a level and strain (2H, 3NT), or pass / X / XX",
        ) from None
