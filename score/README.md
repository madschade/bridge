# score — duplicate bridge scoring

The score of a contract at duplicate, the IMP scale, the dealer and
vulnerability of a board, and scores across contracts for a known or uncertain
number of tricks. Pure Python, with no dependencies.

```python
from score import score, imps, level_scores, expected_score

score(4, "S", 0, True, 10)  # 620: 4S making, vulnerable
level_scores("S", 0, True, 10)  # (170, 170, 170, 620, -100, -200, -300): 1S to 7S
expected_score(4, "S", 0, True, chances)  # the mean score when chances[t] is the chance of t tricks
imps(620 - 170)  # 10
```

A contract is given as its level, its denomination (`C` `D` `H` `S`, or `N`
for notrump), and whether it is doubled (`0`, `1` doubled, `2` redoubled).
Scores are the declaring side's, positive when the contract makes.

| function | returns |
|---|---|
| `score(level, denom, doubled, vul, tricks)` | the score when declarer takes `tricks`, 0 to 13 |
| `level_scores(denom, doubled, vul, tricks)` | the score at each level from 1 to 7, for the same tricks |
| `expected_score(level, denom, doubled, vul, chances)` | the expected score, `chances[t]` being the chance of `t` tricks |
| `imps(difference)` | the IMPs a score difference is worth, signed like it |
| `dealer(board)`, `vulnerability(board)` | the board's dealer (`N` `E` `S` `W`) and vulnerability (`-` `NS` `EW` `all`), repeating every 16 boards |
| `vulnerable(board, seat)` | whether `seat`'s side is vulnerable on the board |

## Develop

```sh
just test    # from the repo root: just score test
```
