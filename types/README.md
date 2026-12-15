# bridgetypes — bridge as types

Suits, ranks, cards, seats, calls, auctions, contracts, deals, boards and
vulnerability, as Python types. Every other Python package in this repo speaks
in them. No dependencies.

```python
from bridgetypes.auction import parse_path
from bridgetypes.board import dealer, vulnerability
from bridgetypes.calls import parse_call
from bridgetypes.cards import Card
from bridgetypes.deal import board_deal, hand_pbn
from bridgetypes.seats import Seat

Card("SA").suit, Card("SA").rank  # S, A: two letters, suit first
parse_call("3N")  # Bid(level=3, strain='N'); also P, X, XX
auction = parse_path("1H/P/1S")  # North dealing
auction.legal_calls()  # what the laws allow next
auction.is_legal(parse_call("2H"))
dealer(2), vulnerability(2)  # E, NS: board 2 of a duplicate set
deal, _ = board_deal(1, 1)  # the deal seed 1 gives board 1
hand_pbn(deal[Seat.NORTH])  # 'QT73.QJ84.QJ5.QJ'
```

| module | holds |
|---|---|
| `suits`, `ranks`, `cards`, `deck` | the four suits and notrump, the ranks and their HCP, a card, and the deck in numbers |
| `seats`, `by_seat`, `by_side`, `by_suit`, `vulnerability` | North to West and the two partnerships, one value per seat, side or suit, and who is vulnerable |
| `calls`, `auction` | a bid, pass, double or redouble, and an auction with the laws it follows: whose turn it is, which calls are legal, when it ends, the contract it reaches |
| `contract`, `doubled` | the contract an auction ends in, and its result in tricks |
| `deal`, `board`, `rng` | deals as PBN, the deal a seed and board number name, a board's dealer and vulnerability, and the random number generator every runtime implements the same way |
| `when` | the hand a call needs, as `bidc` writes it |
| `dds` | how the DDS double-dummy solver numbers suits and strains |

## Develop

```sh
just test    # from the repo root: just types test
```
