# model — bidding models on the deal corpus

Bidding models trained by playing deals from [`data/deals.db`](../data), the
deals with their double-dummy tricks, and measured against par.

## Words

| word | means |
|---|---|
| **deal** | the four hands of one board, with its dealer and vulnerability: one row of the corpus |
| **tricks** | how many tricks a declarer takes in a strain when every card is seen and played perfectly; the corpus holds them for each strain and declarer |
| **contract** | a level, a strain, a declarer, and whether it is doubled: what an auction ends in |
| **score** | the points a contract earns, from its tricks and the vulnerability, North-South's unless said otherwise |
| **par score** | the score when both sides know every card and bid perfectly: each side bids on while it gains, sacrificing when going down doubled costs less than letting the opponents make their contract |
| **IMPs** | the scale a difference between two scores is turned into, rising more slowly than the difference, so that no one deal outweighs the rest; `score.imps` |

## Seats and tables

A **seat** is whatever calls for one of North, East, South and West:

| seat | calls by |
|---|---|
| `learner:a` | model `a`, being trained; seats with the same name share one model |
| `frozen:<run>/<learner>/<copy>` | saved weights, not trained: `frozen:selfplay/a/latest`, `frozen:selfplay/a/round-0500` |
| `system:sayc` | a `bidc` system: `sayc`, `two-over-one`, or any other in `bid/` |
| `pass` | always passes |

A **table** names all four seats. A model sees its own hand, the
vulnerability, the auction, and who sits in each other seat: the same model as
itself, another model, a passer, or a system, by name when its run's tables
name that system.

## Train

```sh
just train configs/constructive.toml # a and partner against two passers
just train configs/selfplay.toml     # a in all four seats, starting from constructive
just train configs/mixed.toml        # a against itself, SAYC, 2/1 and its own earlier copy, starting from selfplay
just resume configs/selfplay.toml    # carry on from the latest weights
```

The three configs are stages, each starting from the last one's weights.
Trained from nothing against itself, a model finds that random auctions climb
into contracts that go down heavily, learns to pass, and once nobody bids
nothing teaches it otherwise. Against passers it learns first to reach good
contracts. Its reward there is `best`: IMPs against the most its side can
score in a contract of its own, so passing out costs it whenever it could have
made something. Against par, a side facing passers is credited with whatever
the passers could have made, and passing out earns it IMPs on half the deals.

A run is set by a TOML config: the deals it trains on, the training settings,
and its tables, each with a weight for how often it is played. The config's
docstring in `src/model/core/config.py` lists every setting.

```toml
[start]                     # learners that start from saved weights
a = "constructive/a/latest"

[data]
train = [1, 90000]          # boards trained on
holdout = [90001, 100000]   # boards only measured on

[train]
rounds = 2000
deals = 512

[[table]]
weight = 2
N = "learner:a"
E = "system:sayc"
S = "learner:a"
W = "system:sayc"
```

Each round draws `deals` training deals and gives each a table, in proportion
to the weights, with North-South and East-West exchanged half the time. Every
seat bids; a learner draws each call from its policy. Each contract is scored
from the deal's tricks, and each side's reward is its IMPs against par, or
with `reward = "best"` against the most it can score in a contract of its own.
Held-out deals are always measured against par. Each
learner then makes the calls that did better than expected more likely, and
those that did worse less likely (PPO). What "expected" means comes from a
critic that sees all four hands: it only grades calls while training, and the
policy that bids never sees more than its own hand.

A table whose frozen seat names a copy the run has not saved yet, such as
`frozen:mixed/a/round-0500` in the run `mixed`, joins once that copy is saved.

A run writes to `model/out/runs/<name>/`, its name being the config's `name`
or else the file's:

| file | holds |
|---|---|
| `config.toml` | the config the run was started or resumed with |
| `<learner>/latest.pt` | the learner's newest weights |
| `<learner>/round-NNNN.pt` | a copy every `save_every` rounds, to measure or play against |
| `<learner>/training.pt` | the critic and the optimisers, for resuming |
| `log.jsonl` | a line a round: each learner's reward, losses and entropy, and every `eval_every` rounds each table measured on held-out deals |

Measured on held-out deals, each model takes its likeliest call and each table
is played both ways round, so the two pairs hold the same cards. A table where
both pairs are the same model always scores level; its IMPs from par say how
well that model bids.

## Measure

```sh
just measure sayc
just measure N=frozen:selfplay/a/latest E=system:sayc S=frozen:selfplay/a/latest W=system:sayc
```

`model measure` bids each deal at a table, scores the contract it reaches from
the deal's tricks, and compares the score with the par score. It prints the
IMPs from par a board, each side's IMPs against par, how the IMPs are spread,
the contracts that gave most away, and the boards furthest from par.
`--boards`, `--first` and `--jsonl PATH`, which writes every board's result,
work as `model measure --help` says. Measure a trained model on boards it was
not trained on: `--first 90001` with the default split.

Par is a hard standard. It assumes the best sacrifice and the right penalty
double are always found, and double-dummy tricks assume a perfect opening lead
and perfect play, so even good bidding stays some IMPs from it. Its use is in
comparing one way of bidding with another on the same deals.

## Develop

```sh
just test    # from the repo root: just model test
```
