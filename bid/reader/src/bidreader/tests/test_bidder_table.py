"""A compiled system, as `bidc emit` writes it, answers as `bidc bid` does on
random deals, now and then with a stray hand or bid."""

from __future__ import annotations

import random

import pytest

from bidreader.bid import segments_of
from bidreader.bidder import System
from bridgetypes.auction import Auction
from bridgetypes.calls import PASS, Bid, Call, all_bids, parse_call
from bridgetypes.cards import DECK, Card
from bridgetypes.deck import HAND_SIZE

from .conftest import bidc, emit, mini

#: Seats at the table, and the most calls an auction drawn here runs to.
SEATS = 4
MAX_CALLS = 40
#: How often a case is a random hand rather than the dealt one, and how often
#: a call is a bid the system may not make there.
STRAY_HAND = 0.15
STRAY_BID = 0.1
#: How far above the standing bid a stray bid goes, at most.
STRAY_REACH = 5
DEALS = 60
SEED = 20261217


@pytest.fixture(scope="module")
def compiled(tmp_path_factory) -> System:
    py, _ = emit(tmp_path_factory.mktemp("emit"))
    return mini(py)


def draw_cases(bidder: System, rng: random.Random, deals: int) -> list[str]:
    """Cases a line, `<auction>\\t<hand>`: the auctions `bidder` bids on random
    deals, now and then with a random hand or a stray bid."""
    out: list[str] = []
    for _ in range(deals):
        deck = list(DECK)
        rng.shuffle(deck)
        hands = [deck[k * HAND_SIZE : (k + 1) * HAND_SIZE] for k in range(SEATS)]
        made: list[Call] = []
        while len(made) < MAX_CALLS and not Auction(tuple(made)).finished:
            hand = hands[len(made) % SEATS]
            text = "/".join(c.segment for c in made) or "-"
            out.append(f"{text}\t{' '.join(hand)}")
            if rng.random() < STRAY_HAND:
                out.append(f"{text}\t{' '.join(rng.sample(DECK, HAND_SIZE))}")
            call = bidder.bid(made, hand) or PASS
            last = max((c.rank for c in made if isinstance(c, Bid)), default=-1)
            if rng.random() < STRAY_BID and last < len(all_bids()) - 1:
                higher = all_bids()[last + 1 : last + 1 + STRAY_REACH]
                call = rng.choice(higher)
            made.append(call)
    return out


def python_answers(bidder: System, cases: list[str]) -> list[str]:
    out: list[str] = []
    for line in cases:
        auction, hand = line.split("\t")
        call = bidder.bid([parse_call(s) for s in segments_of(auction)], map(Card, hand.split()))
        out.append("P false" if call is None else f"{call.segment} true")
    return out


def test_the_python_bidder_answers_as_bidc_bid(compiled):
    bidder = compiled
    cases = draw_cases(bidder, random.Random(SEED), DEALS)
    assert len(cases) > 300
    lean = bidc("bid", "--system", "mini", stdin="".join(f"{c}\n" for c in cases)).splitlines()
    ours = python_answers(bidder, cases)
    assert len(lean) == len(cases)
    differ = [(c, a, b) for c, a, b in zip(cases, lean, ours, strict=True) if a != b]
    assert differ == []
    # Some cases are calls the system makes and some it has none for.
    assert any(x.endswith("true") and not x.startswith("P") for x in ours)
