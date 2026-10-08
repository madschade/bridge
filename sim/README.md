# bridgesim — bots bidding and playing against each other

A team is a bidding system and a way of playing. Two teams sit at a table as a
`Lineup`, North-South and East-West. Each seat bids by its team's system,
through `bidc`'s bidder, and the result is scored at duplicate. A team plays
one of two ways:

- **by a strategy**, `Team("sayc", "basic")`: each card chosen by a `.play`
  strategy, through `playc`'s runtime
- **double dummy**, `Team("sayc", double_dummy=True)`: seeing every card and
  playing perfectly, through the DDS solver

A double-dummy team can play a strategy team card by card. When both teams are
double dummy, declarer's tricks follow from the cards alone, so the hand is
scored from the solver without playing it. A team that only bids
(`bid_hand`) needs neither.

## Setup

```sh
just dds         # build the double-dummy solver and install it
just prepare     # export every system and build every strategy into out/
just test
```

The double-dummy solver is [DDS](https://github.com/dds-bridge/dds), through its
Python package `dds3`. `dds3` is not published on PyPI, so `just dds` builds its
wheel from a checkout of DDS at `../../dds-bridge/dds` relative to this repo
(another path is `just dds <checkout>`), and `uv` installs it from there by
name. The build needs [Bazelisk](https://github.com/bazelbuild/bazelisk); its
first run downloads DDS's pinned compiler toolchain.

From the repo root these are `just sim prepare`, and so on. The simulator reads
`out/systems/<id>/` (as `bidc export --all` writes it) and
`out/strategies/<id>/` (as `playc build` writes it), so run `prepare` again
after changing a system or a strategy.

## From the command line

```sh
just batch sayc/basic two-over-one/basic 20     # 20 deals, one line each
just compare sayc/basic two-over-one/basic 500  # a 500-board duplicate match
```

A team is `system/strategy`, or its system alone with `--double-dummy` naming
it: `--double-dummy ns` or `ew` for `batch`, `a` or `b` for `compare`, once per
double-dummy team.

```sh
uv run bridgesim compare sayc two-over-one --double-dummy a --double-dummy b
uv run bridgesim compare sayc sayc/basic --double-dummy a
```

Both commands use one worker per core unless given `--workers`. `bridgesim batch --json`
prints one result per line, and `bridgesim compare --json` prints the report as
JSON.

## From Python

```python
from bridgesim import Lineup, Team, bid_hand, play_hand, run_hand, run_batch, compare

sayc, two_over_one = Team("sayc", "basic"), Team("two-over-one", "basic")
lineup = Lineup(ns=sayc, ew=two_over_one)

bidding = bid_hand(deal, lineup, dealer="N")  # the auction only
play = play_hand(deal, contract, lineup, seed=1)  # the play only, in a given contract
result = run_hand(deal, lineup, board=1, seed=1)  # bid, play and score

for result in run_batch(1000, lineup, seed=1):  # each hand as it finishes
    print(result.board, result.contract, result.score)

report = compare(1000, sayc, two_over_one, seed=1)
print(report.summary())
```

A deal is the four hands, `{"N": ("SA", "SK", ...), "E": ..., "S": ..., "W": ...}`,
each card suit then rank. A contract is `playc`'s `Contract`: `Contract(4, "S",
"N")`, or `Contract.parse("4SX", "N")` for one doubled.

| function | does | returns |
|---|---|---|
| `bid_hand(deal, lineup, dealer)` | each seat calls by its system until the auction ends | `Bidding`: the calls and the final contract, or none when passed out |
| `play_hand(deal, contract, lineup, seed)` | each seat plays by its team's strategy or double dummy, declarer playing dummy | `Play`: declarer's tricks and every card |
| `run_hand(deal, lineup, board, seed)` | bids, plays and scores; the board number sets the dealer and vulnerability | `HandResult` |
| `run_batch(n, lineup, seed)` | `run_hand` on `n` random deals, boards 1 to `n` | an iterator of `HandResult` |
| `run_matches(n, a, b, seed)` | each deal at two tables, the teams swapping sides | an iterator of `Match` |
| `compare(n, a, b, seed)` | `run_matches`, totalled | `Report` |

Every function takes an optional `library`, a `Library` naming another
directory to read systems and strategies from. Every result has `to_json`.

### Boards and workers

Each board is dealt from the seed and its own number alone
(`board_deal(seed, board)`), so the same seed gives the same deals and the same
play, and any board can be made without the ones before it. `run_batch`,
`run_matches` and `compare` take `first`, the board to start from, and
`workers`, the number of processes that share the boards (`None` is one per
core). Results come back in board order whatever the number of workers, and
only a few chunks of boards are held at a time, so a run of millions streams.

A script that uses more than one worker must start from an
`if __name__ == "__main__":` block, since each worker process imports it
afresh.

### Results

A `HandResult` holds the board, the deal, the lineup, the `Bidding`, the
`Play` (none when passed out; no cards when both teams were double dummy) and
`score`, North-South's duplicate score.

Each call in a `Bidding` carries what the bidder said about it: the rule's
`why`, what it `promises`, and `found`. `found` is false when the system had no
rule for the auction, and the seat passed for want of one. A system's export
holds the auctions it produces by itself, so this happens when the opponents,
playing another system, make a call it never makes. `Bidding.unfound` counts
them.

### Matches

Each deal is played at two tables. Team A sits North-South at the first and
East-West at the second, so both teams hold the same cards in each direction,
and the difference between the two North-South scores, in IMPs, is the result
of the board.

For each team, a `Report` gives:

| field | is |
|---|---|
| `imps`, `imps_per_board` | IMPs won, in total and per board |
| `won`, `lost`, `tied`, `win_rate` | boards won and lost on IMPs; a tie counts as half a win |
| `declared`, `made`, `make_rate` | contracts the team declared, and how many made |
| `contracts` | how often it declared each contract, as `4S` or `3NX` |
| `calls`, `unfound` | calls the team made, and how many had no rule |

`report.boards` counts the boards, and `report.summary()` is the text the
command line prints.

## The corpus

`bridgesim.corpus` builds and reads `data/deals.db`, the simulator's deals with
their double-dummy tables (`just corpus 100000`); [`data/`](../data) describes
it.

## Scoring

`bridgesim.scoring` holds the duplicate score of a result, the IMP scale, and
the dealer and vulnerability of a board number, repeating every 16 boards.
