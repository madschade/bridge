# Plan: a faster `check`, and the checks proved

Tracking doc for making `bidc check` (and `build`, which runs the same walk) at
least as fast as the Python `bidc` on every system, and for proving each check
means what it reports. Items move to `DESIGN.md` as they are done.

## Where things stand

`check` is `build` without writing: one walk (`Build.build`), with the checks
inside it, each position's in its own task (`expansionOf` calls `check`). There
is no second pass to fold away; TODO.md's entry said there was.

Timings from `DESIGN.md`:

| System         | Python `check` | Lean `check` | Lean `build` | Lean `build` CPU |
| -------------- | -------------- | ------------ | ------------ | ---------------- |
| `sayc-booklet` | (not measured) | 9.2 s        | 8.6 s        | 35 s             |
| `sayc`         | 116 s          | 169 s        | 157 s        | 365 s            |
| `two-over-one` | 120 s          | 230 s (old)  | (not measured) |                |

On `sayc` the build keeps about 2.3 of the 10 cores busy: the walk runs in one
thread, and the workers wait on it, or it on them.

## Profile: `check` on `sayc-booklet`

macOS `sample`, 1 ms, over the whole run (9.2 s, 55 s CPU):

- **The walk thread** spends 5,530 of its 5,616 samples in `build` waiting for
  a position's task (`lean_task_get`). The walk itself costs nearly nothing;
  what limits it is how long each task takes.
- **Before the walk**, translating the program takes about 730 samples (0.7 s),
  in one thread, mostly `Surface.subst` replacing strings in rules.
- **The workers** (54,132 samples in all), time inside each function counting
  what it calls:

  | Function                                   | Samples | Share |
  | ------------------------------------------ | ------- | ----- |
  | `expansion` (a position's whole task)      | 48,509  | 90 %  |
  | `System.shownBy` → `callsIn` → `callsAt`   | 19,612  | 36 %  |
  | `check`                                    | 13,841  | 26 %  |
  | `State.dealable`                           | 13,131  | 24 %  |
  | `Mask.spread` (nearly all from `dealable`) | 12,264  | 23 %  |
  | `Mask.fromBits`                            | 7,658   | 14 %  |
  | `__gmpz_init_set` (copying big numbers)    | 7,514   | 14 %  |
  | `honoursOf`                                | 5,596   | 10 %  |

  Shares overlap: a function's samples include those of what it calls.

`State.dealable` is computed about four times for each position: once by the
walk thread (`Graph.lean:197`, before it queues a position), and three times in
the task (`Graph.lean:239` and `:252`, `Check.lean:357`). Each computes
`Mask.spread` nine times (three other seats, three metrics), and each `spread`
ANDs the mask with every value's at-least mask in turn: up to 38 ANDs of
93,692-bit numbers, each making a new 12 KB number.

## Steps

Each step keeps every golden output identical (`lake test`) and is timed on
`sayc-booklet`. `sayc` and `two-over-one` are run only when asked, one at a
time.

1. **Done: `dealable` once per position.** Worked out once in the task and
   handed to `offersNoting`, `expansionOf` and `check`; the expansion keeps only
   whether it is empty (`dealt`), for the walk's gaps, as a mask per waiting
   expansion added 30 % to peak memory. A gap already met is not worked out
   again. `check` on `sayc-booklet`: 9.19 s → 7.15 s, CPU 55 s → 45 s, peak
   memory 1.49 → 1.61 GB (workers now run further ahead of the walk; Python's
   is 1.84 GB). Golden outputs unchanged.
2. **Done: `Mask.spread` by halving.** `lastTrue p lo hi` finds a `v` that
   `p` holds for and, below `hi`, not `v + 1`, by halving (`lastTrue_spec`;
   no monotonicity needed). `spread` runs it on "the at-least mask holds all
   of `m`" and "meets `m`", up to the metric's greatest value, now kept in its
   table (`Metric.top_eq`: folding it from the values on every call made
   `check` 45 % slower). Proved against the classes: every class in the mask
   is between the two ends and some class is at each (`spread_spec`), none
   for an empty mask (`spread_eq_none`). `check` on `sayc-booklet`: CPU 45 s →
   40 s, wall 7.15 s → 7.0 s, peak memory 1.51–1.57 GB. The walk thread now
   waits 87 % of the time (was 98 %); `spread` is out of the profile.
3. **Done, no measured gain: the refined-universe path** (`callsIn`,
   `callsAt`, `honoursOf`). A term no holdable class meets gets no bits
   (`termBitsIn`, `holdsBits_termBitsIn`), and a class's honours are made
   distinct through a hash set instead of `eraseDups` (`once`, `mem_once`;
   same order). `check` on `sayc-booklet`: CPU 40 s → 42.8 s, wall 9.8 s,
   peak memory 1.59 GB, measured with another VM busy (load 3.5); golden
   outputs unchanged. Building the honours is now 5 % of `expansionOf` and the
   terms' bits 6 %; what is left in `callsIn` is `pickBits` itself (26 %):
   each refined class, for each of its honours, searching the offers.
4. **Done: masks from bits by words.** The copies came from `Mask.fromBits`,
   called by `Universe.mask` and `Universe.lift` on arrays with a bit per
   split hand; it halved down to single bits, a call, a number and a shift
   per bit. It now halves down to `wordSize` (32) bits and reads those into a
   small number with `Mask.word` (`testBit_word`, `testBit_fromBits`), by
   doubling, which stays in Lean's inline arithmetic where a shift does not.
   `check` on `sayc-booklet`: CPU 42.8 s → 36.0 s, wall 6.4 s (load 6 from
   another VM), peak memory 1.59 → 1.48 GB; golden outputs unchanged. `check`
   is now 18 % of `expansionOf` (was 34 %); `callsIn` is 75 %, most of it
   `pickBits`, each refined class's honours searching the offers.
5. **Done: translation in parallel.** Each `on` set's situations are worked
   out in their own task, and joined in the order written, with their
   problems; translating only ever appends problems (`report`), so the result
   is the one-after-another one. `check` on `sayc-booklet`: wall 6.4 s →
   5.4–5.6 s, CPU 36–37 s, peak memory 1.52–1.60 GB (Python's is 1.84 GB);
   golden outputs unchanged.
6. **Done: classes that read alike share their calls.** Over the 278
   positions of `sayc-booklet` where offers ask where honours are, `pickBits`
   ran 45.3 million times (a class, one of its honours) for 224,008 distinct
   answers: a position's holdable classes read off the tables in one or two
   ways. A class now takes the calls of the first class that reads alike
   (`HonourTables.agree`: the same bit in every term's bits, and in
   `dealable`; `pickBits_agree`), each honours worked out once and filed in
   an array by its key (`Honours.key`, below `keyCount`, 12⁴; each class's
   keys worked out once for the run, `keyedOf`). An entry names the class it
   was worked out for, so the proof needs no more of keys than that a class's
   honours are its keys' and the rest (`KeyedHonours.exists_iff`). Each
   class's calls hold the same calls as before (`callsInShared_contains`).
   `check` on `sayc-booklet`: CPU 37 s → 32 s, wall 5.5 s → 5.0 s (load 8 from
   another VM), peak memory 1.57–1.61 GB; golden outputs unchanged. A hash
   map in place of the array gained nothing: hashing and comparing honours
   cost what `pickBits` did.
7. **Done: `sayc` measured once** (after step 6, load 4–7 from another VM):
   `check` 169 s → 141 s wall, 505 s CPU, peak memory 5.26 GB (Python: 116 s,
   786 s CPU, 6.08 GB). 505 s of CPU over 141 s keeps 3.6 of the 10 cores
   busy: the walk thread, in one thread, is what holds it back now. It
   reports one `cover` error (`20-major-responses.bid:40`, 592 classes after
   1S/P) and one warning.
8. **Done: the pool's maps copied on every change.** A profile of
   `sayc` (30 s, mid-walk): the walk thread waits for expansions 54 % of the
   time and spends 29 % in `queue` and `Pool.release`, nearly all of it
   `Shards.update` copying a map's buckets (`lean_copy_expand_array`) and
   marking the copy shared (`lean_mark_mt`); each of the 10 workers waits
   70 % of the time and loses about as much again there. A value in a
   reference that threads share is never updated in place
   (`lean_is_exclusive` is false for it), so each insert copies the whole map
   of its shard: with 256 shards and about 750,000 positions, a few thousand
   buckets each time. `shardCount` is now 65,536, a few dozen keys a map.
   `sayc-booklet` unchanged (its maps were small), golden outputs unchanged.
   `sayc` `check`: CPU 505 s → 417 s, wall 141 s → 146 s (load 3–8 from
   another VM), peak memory 5.30 GB, same report. The CPU saved was the
   workers'; the wall clock is still set by the walk thread, which waits for
   expansions the workers have not started while they sit idle.
9. **Done: the walk's work first.** The positions the walk reads, and those
   `lookahead` calls past them, are worked out at `walkPriority`; the pool's
   own queueing ahead at the default, behind them. A slot queued at the
   default and not yet started is started at `walkPriority` when the walk
   needs it; whichever thread claims a slot first works it out. A promise not
   used is resolved with nothing, as one freed unresolved blocks what waits
   on it. `sayc` `check`: 146 s → 102 s wall, CPU 417 s → 379 s, peak memory
   5.38 GB, same report (Python: 116 s, 6.08 GB). `sayc-booklet` unchanged
   but peak memory 1.25 GB; golden outputs unchanged.
   `two-over-one` `check`: 230 s (before step 1) → 121 s wall, 414 s CPU,
   peak memory 5.43 GB, no errors (Python: 120 s, 798 s CPU, 6.47 GB).

## The checks proved

Each check is a property of one position, and the checker is proved to report
nothing exactly when the property holds. Over a position's universe `U` (its
holdable classes, or those split by placement), with `choice h` the call a hand
`h` makes there:

| Check | Property proved equivalent to "no diagnostic" | Proved |
| ----- | ---------------------------------------------- | ------ |
| `cover` | every `h ∈ U` has a `choice h` | yes: `coverGap_ne_zero` (`Bid/Build/Sound.lean`) |
| `else` exact | the hands an `else` with needs of its own takes are exactly those its tier's other rules leave | no |
| overlap | no `h ∈ U` fits two calls of the same priority | no |
| duplicate | no rule's call is offered by an earlier rule of its set | no |
| unmeetable | every rule's needs hold for some hand | no |

The checks over the whole graph ("rule never chosen", "`else` never needed",
gaps, cuts at depth) need the reachable positions, so they come after
`Analysis`'s reachable states (`DESIGN.md`).

## Decisions

- **The partial-set witnesses: fixed.** A set without `cover` keeps examples of
  the hands it leaves, named as `cover` names them (`Universe.witnesses`), not
  its hands as the Python held them (`Universe.flat`, removed), whose bits were
  read as class numbers where hands are split by placement. Golden case
  `fast/check/t40`.
- **The incremental cache: `.bidc-cache/`** in the system's folder, per
  position, keyed by its sharing key and the text of its situations and rules.
