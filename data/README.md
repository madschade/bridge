# deals — the deal corpus

`deals.db` is a corpus of deals with their double-dummy tables: for every deal,
the tricks each strain takes from each declarer when all four players see every
card and play perfectly. A deal never changes, so its table is worked out once
and kept. The file is generated and not committed.

## Build

```sh
just data build 100000          # boards 1 to 100000 of seed 1
just data build 100000 7        # the same boards of seed 7
```

A build adds only the boards the file does not hold, and saves as it goes, so
an interrupted build carries on where it stopped and a larger number extends
the corpus. It solves about 50 deals a second on a ten-core Mac (a million in
about six hours).

## Contents

One table, `deals`, one row per board:

| column | holds |
|---|---|
| `seed`, `board` | which board: the simulator's deal for that seed and board number, so the corpus lines up with any run made with the same seed |
| `dealer`, `vul` | the board's dealer (`N` `E` `S` `W`) and vulnerability (`-` `NS` `EW` `all`) |
| `deal` | the four hands in PBN, North first: `N:AKQ2.J52.T98.643 ...` |
| `c_n` … `nt_w` | tricks for the declarer, by strain (`c` `d` `h` `s` `nt`) and declarer (`n` `e` `s` `w`): `s_n` is spades by North, `nt_w` notrump by West |

## Use

In SQL:

```sh
sqlite3 data/deals.db "SELECT avg(max(nt_n, nt_s) >= 9) FROM deals"   # how often North-South make 3NT
```

In Python:

```python
from deals.core.corpus import Corpus

with Corpus() as corpus:
    for b in corpus.boards():
        b.deal, b.tricks["s_n"]  # the hands, and spades by North
        b.declarer_tricks(contract)  # for a playc Contract
    corpus.db.execute("SELECT ...")  # any query of your own
```

`deals.core.par` gives a board's par score from its tricks, dealer and
vulnerability (`par_score(board)`), and the most a side scores when the
opponents never bid (`best_score(board, "NS")`).
