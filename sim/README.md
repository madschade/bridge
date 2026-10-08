# bridgesim — bots bidding and playing against each other

A team is a bidding system and a play strategy: `Team("sayc", "basic")`. Two
teams sit at a table as a `Lineup`, North-South and East-West. Each seat bids
by its team's system, through `bidc`'s bidder, and plays by its team's
strategy, through `playc`'s runtime. The result is scored at duplicate.

## Setup

```sh
just prepare     # export every system and build every strategy into out/
just test
```

From the repo root these are `just sim prepare`, and so on. The simulator reads
`out/systems/<id>/` (as `bidc export --all` writes it) and
`out/strategies/<id>/` (as `playc build` writes it), so run `prepare` again
after changing a system or a strategy.

## From the command line

```sh
just batch sayc/basic two-over-one/basic 20     # 20 deals, one line each
just compare sayc/basic two-over-one/basic 500  # a 500-board duplicate match
```

`bridgesim batch --json` prints one result per line, and `bridgesim compare
--json` prints the report as JSON.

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
| `play_hand(deal, contract, lineup, seed)` | each seat plays by its strategy, declarer playing dummy | `Play`: declarer's tricks and every card |
| `run_hand(deal, lineup, board, seed)` | bids, plays and scores; the board number sets the dealer and vulnerability | `HandResult` |
| `run_batch(n, lineup, seed)` | `run_hand` on `n` random deals, boards 1 to `n` | an iterator of `HandResult` |
| `run_matches(n, a, b, seed)` | each deal at two tables, the teams swapping sides | an iterator of `Match` |
| `compare(n, a, b, seed)` | `run_matches`, totalled | `Report` |

Every function takes an optional `library`, a `Library` naming another
directory to read systems and strategies from. The same seed gives the same
deals and the same play, and every result has `to_json`.

### Results

A `HandResult` holds the board, the deal, the lineup, the `Bidding`, the
`Play` (none when passed out) and `score`, North-South's duplicate score.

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

`report.matches` holds every board, and `report.summary()` is the text the
command line prints.

## Scoring

`bridgesim.scoring` holds the duplicate score of a result, the IMP scale, and
the dealer and vulnerability of a board number, repeating every 16 boards.
