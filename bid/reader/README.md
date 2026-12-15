# bidreader — the `System` compiled systems extend

`bidc emit` compiles each bidding system to a class, `Sayc` for `sayc`, that
extends `bidreader.bidder.System` and holds the system's decision table.
`System` answers: holding these thirteen cards, after these calls, what does
the system call, and what does each call it makes there mean? It needs only
the standard library and [`bridgetypes`](../../types), not the compiler.
`ts/bidder.ts` is its TypeScript twin.

```python
from bridgetypes.calls import PASS
from bridgetypes.cards import Card
from systems.index import SYSTEMS  # where `bidc emit --python-out systems` wrote it

hand = [Card(c) for c in "SA SK SQ S3 S2 HA HK H2 D4 D3 D2 C3 C2".split()]
sayc = SYSTEMS[0].load()
sayc.bid([PASS], hand)  # Bid(1, S), or None where the system has no call
sayc.choose([PASS], hand)  # the same call as a `Choice`, with its rule's why and promises
sayc.calls([PASS])  # each call the system makes there, with what it means
sayc.has_calls([PASS])  # whether it makes any
```

The hand is thirteen `Card`s, suit then rank (`SA`, `HT`, `C2`); the auction
is the `Call`s so far, from the dealer. A system replays the auction by its
rules, so it answers after calls it never makes itself, such as the
opponents' in another system. `calls` gives each call some hand the seat can
hold makes there, as a `CallOption`: its `When`, its text and its priority.
After passes alone it gives none: that position is the opening one.

## The TypeScript runtime

`ts/runtime.ts` holds what a website needs around a system: a hand's facts and
valuations, whether it meets a `when`, the laws of the auction, the contract an
auction reaches, and the result of a contract. It is kept rule for rule the
same as the Python modules here, and conformance cases hold the two together:

```sh
python -m bidreader.runtime --out out/ts           # runtime.ts, and conformance.json: Python's answers
python -m bidreader.runtime --out out/ts --check   # check Python and TypeScript against them
```

The TypeScript runs under `node` 22.18 or later, which runs `.ts` files as
they are.

## Modules

| module | does |
|---|---|
| `bidder` | `System`, `SystemEntry` (an index's entry) and `load_emitted` (an emitted folder's index, from anywhere); `ts/bidder.ts` its twin |
| `choose` | a hand, a position, and a `Choice`: the call made there with what the system said |
| `when` | the facts and valuations of a hand, and whether it meets a `when` |
| `runtime` | writes and checks the TypeScript runtime's conformance cases |
| `bid` | `python -m bidreader.bid <folder> <id>`: a compiled system bidding cases from standard input, as `bidc bid` does; `ts/bid.ts` and `ts/calls.ts` likewise in TypeScript |

## Develop

```sh
just bid test               # from the repo root: the compiler's tests, then these on the compiled `mini` fixture
just bid runtimes <id>      # both languages against `bidc bid` at every position of a system
```
