# score — bridge scoring

The score of a contract at duplicate, the IMP scale, the dealer and
vulnerability of a board, and scores across contracts for a known or uncertain
number of tricks. Pure Python, with no dependencies.

```python
from score.duplicate import imps, score
from score.expected import expected_score, level_scores
from score.types import Denom, Doubled

S, X0 = Denom.SPADES, Doubled.UNDOUBLED
score(4, S, X0, True, 10)  # 620: 4S making, vulnerable
level_scores(S, X0, True, 10)  # (170, 170, 170, 620, -100, -200, -300): 1S to 7S
expected_score(4, S, X0, True, chances)  # the mean score when chances[t] is the chance of t tricks
imps(620 - 170)  # 10
```

A contract is given as its level, a `Denom` and a `Doubled`; seats are `Seat`,
sides `Side` and vulnerability `Vulnerability`, all in `score.types`.
Scores are the declaring side's, positive when the contract makes.

| function | returns |
|---|---|
| `score(level, denom, doubled, vul, tricks)` | the score when declarer takes `tricks`, 0 to 13 |
| `level_scores(denom, doubled, vul, tricks)` | the score at each level from 1 to 7, for the same tricks |
| `expected_score(level, denom, doubled, vul, chances)` | the expected score, `chances[t]` being the chance of `t` tricks |
| `imps(difference)` | the IMPs a score difference is worth, signed like it |
| `dealer(board)`, `vulnerability(board)` | the board's dealer and vulnerability, repeating every 16 boards |
| `vulnerable(board, seat)` | whether `seat`'s side is vulnerable on the board |
| `Chicago()` | a four-deal Chicago game: `.dealer`, `.vulnerability`, `.record(level, denom, doubled, declarer, tricks)`, `.scores`, `.total`, `.over` |

## Develop

```sh
just test    # from the repo root: just score test
```
