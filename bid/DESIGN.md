# A formal bidding-system compiler, in Lean

The `.bid` language gets a definition in Lean: what a system means, as a
function from a position and a hand to a call. The compiler is written in
Lean against that definition. Its checks are proved sound against it, and it
emits each system as a module of TypeScript, Python and Rust that bids from
an auction and a hand.

`bidc`, in `src/`, stays the working compiler until this one compiles the same systems to
the same calls and writes the same files.

## Goals

- **Every case defined.** What a system does at every position, for every
  hand, follows from one definition of the language, not from special cases
  in the compiler. A new feature is a definition in the prelude or a
  translation into the core language, with a lemma saying what it does.
- **Checks that are proofs.** Each check decides its property, and a theorem
  says so.
- **Separate concerns.** Reading `.bid`, the meaning of a system, the checks,
  the walk that builds the tree, and printing each output are separate layers
  (see Layers).
- **Faster than `bidc`.** On every system, `build` takes no more wall-clock
  time than `bidc build` on the same machine. Speed comes from how the work is
  laid out (see Execution), not from tuning one place at a time.
- **Generated code.** Each system compiles to TypeScript, Python and Rust that
  bids from an auction and a hand.

The prebuilt tree (`graph.json`, `bids.json`, `bids.db`, the web shards)
stays: it is how this compiler is compared with `bidc`, and `sim` and bridgle
read it. Generated code comes after, beside it.

## Layers

Each layer imports only the layers above it.

| Layer       | Holds                                                                                          | Reads `.bid`? | Does IO? |
| ----------- | ---------------------------------------------------------------------------------------------- | ------------- | -------- |
| `Spec`      | Bridge: cards, hands, seats, calls, auctions and their legality.                               | no            | no       |
| `Hands`     | Hand classes, metrics, constraints, and the universe of classes as bitsets.                   | no            | no       |
| `Core`      | The core language: guards, rules, systems, the state of an auction, and their meaning.        | no            | no       |
| `Surface`   | Reading `.bid` text, and translating each surface feature into `Core`.                         | yes           | no       |
| `Analysis`  | The checks, each a function with a proof that it decides its property. The reachable states.  | no            | no       |
| `Lower`     | `Core` to a decision table that belongs to no target language.                                 | no            | no       |
| `Emit`      | One printer per language: a decision table to source. No logic.                                | no            | no       |
| `Cli`       | The `bidc` command: files in, reports and generated code out.                                  | yes           | yes      |

## The core language

Everything a `.bid` file says reduces to this:

```
Rule      := { guard : Guard, call : CallPattern, needs : fit → Needs, priority : Int,
               effects, meaning : Meaning }
Situation := { guard : Guard, specificity, fallback, partial, domain, rules : List Rule }
System    := { root : Situation, situations : List Situation, maxDepth }
```

- A **guard** is a boolean expression over *observations* of the state:
  who opened and with what, each seat's last bid and its tag, counts of calls,
  the standing contract, each side's fit, force and question awaited, flags.
  The observations are a fixed, small set of functions `State → Value`, defined
  in `Core`. Every condition a `.bid` guard writes (`partner-opened 1-major as
  M`, `uncontested`, `our-calls-since-opening 0`) is a definition in terms of
  them, in a prelude `.bid` file, so a new condition is a new definition, not a
  compiler change.
- A **constraint** is an OR of ANDs of bounds on metrics, as in `bidc`. A
  partnership total (`team-hcp 25+`) is an atom that reads partner's shown
  hands from the state, so a constraint means a set of hands *at a state*.
- **Effects** are what a call does to the state besides showing hands: the
  force it places, the question it asks, the suit it agrees or shows, the flags
  it sets, its tag.
- A **meaning** is the prose: `shows`, `why`, `alias`. It has no effect on
  which call is chosen.
- A situation's `cover`, and a rule's `else`, are what the system asserts and
  `Analysis` checks: `cover`, that every hand that can reach a position the
  situation describes gets a call; `else`, that the rule's needs are exactly
  the hands its siblings leave.

The meaning of a system is three functions:

```
choose : System → State → Hand → Option Rule    -- the applicable rule of highest priority
step   : System → State → Call → State          -- the state after a call
shown  : System → State → Call → Set Hand       -- { h | choose s h makes the call }
```

`step` narrows the caller's shown hands by `shown`, applies the rule's
effects, and appends the call. A call's shown hands are the hands that choose
it, so what a call shows is defined once, by `choose`, not computed beside it.

### Surface features, translated

Each surface feature is a function from its syntax to core rules, with a lemma
that says what it does in terms of `choose`.

| Feature            | Translates to                                                                                         |
| ------------------ | ----------------------------------------------------------------------------------------------------- |
| `on` situation     | A core situation for each value of the variables its guard binds, its rules' text filled in with them. |
| most specific wins | `System.tiers`: the situation with the most clauses whose guard holds; the first written among equals. |
| `fallback`         | A situation that applies only where no other does.                                                     |
| `partial`          | Its rules in the first tier, the matching fallback's in the second; a call the first tier has is its own. |
| `block`, `use`     | The block's rules, spliced in.                                                                         |
| `ladder`, `use(T=H)` | The ladder's rules with its parameters substituted.                                                |
| `extend`, `remove`, `replace` | Edits to the set of declarations, applied before translation.                             |
| `const`            | Substitution, after every `replace`.                                                                   |
| `else`             | A bare `else`: a catch-all rule. With needs of its own: a rule marked `isElse`, which `Analysis` checks. |
| `cover`            | The situation's `cover`, which `Analysis` checks.                                                      |

### Hands, classes and the universe

A `Hand` is thirteen cards. A `HandClass` is a shape, an HCP count, and how
many aces and kings. Every metric but those of where honours are is defined on
the class, so a hand's metric is its class's by construction. The universe is
the 93,692 classes some hand has. A set of classes is a bitset, and
every check is bitset arithmetic. Constraints on where honours are use the
refined universe, as in `bidc`.

Checks run as compiled Lean code over bitsets. Each is a function returning a
`Bool` or a list of counterexamples, with a theorem that it is `true` exactly
when its property holds. The proofs are about the algorithm; the kernel does
not evaluate the universe.

## The properties

| Property         | Statement                                                                                             |
| ---------------- | ----------------------------------------------------------------------------------------------------- |
| Cover            | For each situation marked `cover`, every reachable state it applies at, and every dealable hand there, `choose` gives a rule. |
| No overlap       | At every reachable state, no hand meets two rules of the same, highest, priority with different calls. |
| One meaning      | Two rules that make the same call at the same state have the same effects.                            |
| Exact `else`     | An `else` rule's needs are the hands its siblings leave.                                              |
| No dead rule     | Every rule is chosen for some hand at some reachable state.                                           |
| Forcing kept     | After a forcing call, partner's `shown` for pass is empty; after a game force, below game too.        |
| Equivalence      | Two systems choose the same call at every reachable state, for every hand.                            |
| Sharing          | Two states equal on every observation the system's guards read, and on shown hands and effects, choose alike. |
| `when` exact     | The exported constraint, evaluated by each runtime, holds for exactly the hands its meaning does.    |
| Universe exact   | A hand class is in the universe exactly when some hand has it.                                        |

## How it is checked

| What                                                    | How                                                                                     |
| ------------------------------------------------------- | --------------------------------------------------------------------------------------- |
| The definitions do what the properties say             | Theorems, beside the definitions.                                                        |
| The definitions say what bridge and the systems say    | Theorems about concrete cases (`example : … := by decide`), beside the definitions; a system's `.conf` cases, as theorems about it. |
| Code outside Lean: the generated modules, the parser on real files | Tests that run the generated code and compare it with the Lean definitions on the same inputs. |

`lake build` checks every theorem; a false one fails the build. A concrete
case too large for the kernel to evaluate, such as the size of the universe, is
proved with `native_decide`, which trusts Lean's compiled code.

## Execution

The definitions are written to be read and proved about: a constraint holds of
one class, a call is chosen for one hand. The compiler does not run them class
by class. It runs an execution layer laid out as `bidc`'s numpy code is, each
operation proved equal to its definition:

- **The universe as columns.** For each metric, each class's value, in one
  flat array; for each metric and value, the mask of classes with at least
  that value. A constraint's mask is AND and OR of those masks.
- **Work over a mask's members.** A mask is read into its members once, a
  machine word at a time; counts, least and most values and medians
  (`Mask.bounds`, `Mask.spread`) read the columns at those members only, never
  the whole universe.
- **What each call shows, by mask operations.** Each offer's hands, less those
  an offer that beats it takes (`bestMasks`).
- **Honours read once per class.** Where offers ask where honours are, each
  class's honours (how many of the ace, king and queen, and of the ace and
  king, each suit holds: the refined classes, 2,116,496 of them) are worked
  out once. A term's bounds on the class are read as bits off its mask, and
  only its bounds on where honours are are tested for each of the class's
  honours. No placement is tried one at a time.
- **A pool of positions.** What a position offers and what each call shows
  depend only on its key and situation; each is a task, queued as soon as a
  position before it is worked out and run when a core is free. The walk that
  builds the tree runs in one thread, reads each position from its task and
  makes the states after it from its own, so the tree is the one a walk in one
  thread builds.
- **Each clause once.** A guard is its clauses, joined with `,`. The clauses
  of every situation's guard are kept once each, and at a position each is
  evaluated the first time a guard needs it and kept for the others
  (`Dispatch`, `tiersIn_eq`).

`build` is timed on every system with every change to the execution layer,
and its files compared with `bidc`'s (`Speed` under Progress).

The faster forms so far:

| Definition                          | Faster form                                                         | Theorem                          |
| ----------------------------------- | ------------------------------------------------------------------- | -------------------------------- |
| `Constraint.mask`                   | AND, OR and XOR of per-metric at-least masks, built once            | `Constraint.fastMask_eq`         |
| `shownIn`, once per call            | every class's calls in one pass, each call's hands read off it      | `shownOf_callsIn`                |
| `pickClass` with no placement asked | each offer's needs read as bits                                     | `pickPlain_eq`                   |
| `pick` at every placement           | one placement for each way the offers read placements, each read once | `pick_congr`, `exists_reps`      |
| `shownIn` where no offer asks where honours are | `best` run over masks: each offer's hands, less those an offer that beats it takes | `testBit_bestMasks`, `shownPlain_eq`, `shownBy_eq` |
| `Mask.toBits`                       | pieces appended onto one array                                      | `toBits_eq_toBitsFast` (`csimp`) |
| `placements`                        | each shape's placements built once                                  | `placements_eq_placementsKept` (`csimp`) |

A `@[csimp]` theorem makes the compiler run the faster form wherever the
definition is used. Tables over the universe are lazy (`Thunk`), so a run
builds only those it reads. Proofs never evaluate the universe or a table built
over it: a lookup is proved for any table whose entries are right, and the
table is shown to be one.

## Generated code

The use cases, and what each needs:

| Use                                   | Needs                                                                       |
| ------------------------------------- | --------------------------------------------------------------------------- |
| Browsing a system, comparing two      | `calls(auction)`: each call the system makes there, its meaning and what it shows. |
| Practice, feedback                    | `bid(auction, hand)`, and why the hand did not choose another call.         |
| A table bot (Python Worker)           | `bid(auction, hand)`, with no data files.                                   |
| Simulations, models (Python, at volume) | `bid(auction, hand)`, fast: Rust, called from Python.                    |
| Auction mechanics                     | Legal calls, the contract, seats: from `Spec`, emitted the same way.        |

A generated module replays the auction with `step` and answers with `choose`.
The tree is one output among others, for analysis and debugging.

## Decisions

- **Lean 4, the standard library only.** Pinned in `lean-toolchain`. Mathlib
  and Batteries are added only when a proof needs them.
- **Masks are the shown hands at run time.** A generated module holds shown
  hands as bitsets over the universe, the same representation the proofs use.
- **Forces fixed in `Core`.** How an obligation passes from call to call (a
  game force lasts until game; an invitation at game invites nothing) is one
  function in `Core`, with a lemma per case, the same for every system.
- **The state is a fold over the calls.** Its fields are fixed in `Core`, and
  each call updates them. A guard reads only the state, so two auctions that
  reach the same state have the same future.
- **Conditions are written in a prelude `.bid` file.** A `condition`
  declaration names a guard over the state's fields. `partner-opened 1-major as
  M` is a definition there, not compiler code.
- **Conditions are written in `.bid`'s own syntax, with dotted fields.**
  Clauses are joined with `,` (and) and `|` (or), negated with `not`, compared
  with `=`, `!=`, `<`, `<=`, `>`, `>=`, tested for membership with `in`, and
  bound with `as`. A field is reached with `.`, in kebab-case. A count slot
  takes a comparison, as guards write it now: `our-calls >=1`. A header ends
  at the first run of two or more spaces; the body is the rest of the line, or
  the lines indented beneath.

  ```
  condition partner-opened C as M
    opening.seat = partner, opening.bid in C, opening.bid.strain as M

  condition uncontested  not them.acted

  condition our-calls N  me.calls N

  class 1-major  level 1, strain H S
  ```
- **A hand is its class and its placement.** The placement is which of the
  ace, king and queen each suit holds, which `top`, `ak` and `side-ak` read.
  `choose` takes both. A constraint with no bound on placement is met alike at
  every placement (proved), so only a position whose offers ask about placement
  splits classes by it. There, what a call shows is projected back onto
  classes, over the hands the seat can hold, as `bidc` does: a class shows
  every call one of its placements chooses.
- **Conditions and call classes are a standard library.** They ship with the
  compiler in `bid/prelude/` and are read before every system, with no
  `import`. A system that declares a condition or class of the same name must
  write `replace`.
- **Core guards have no variables.** A rule whose guard binds a variable
  becomes one core rule for each value the variable can take, with the binding
  written as a comparison. `partner-opened 1-major as M` is two core rules, one
  with `opening.bid.strain = H` and one with `= S`.
- **Situations are part of `Core`.** A system is its openings and its
  situations, each with its guard, specificity, `fallback` and `partial`,
  domain and rules; `System.tiers` picks a position's situations as `bidc`
  does. The guards stay separate, without the negation of every more specific
  one.
- **Same calls as `bidc` first.** The first target is the calls `bidc` makes on
  every system, its simplifications included. Changes to them come after, each
  checked by comparing the two systems' calls.
- **Source errors are found eagerly.** Every rule is read before the walk, so
  a problem with what a rule or a guard says is reported whether or not an
  auction reaches it, at its `file:line` and with no auction, and the compile
  goes on. `bidc` reads them as the walk meets them: it misses one no auction
  reaches, names the auction that reached it, and stops on a `use` of a block
  that does not exist. A constraint that cannot be read only for some agreed
  suit, or only for some value of a situation's variables, is reported where
  the walk meets its rule, with the auction, as `bidc` does.

### The state

Per seat, by its place at the table:

| Field                      | What it is                                                                 |
| -------------------------- | -------------------------------------------------------------------------- |
| `shown`                    | The hands its calls have shown, as a mask.                                 |
| `calls`                    | How many calls it has made, passes included.                               |
| `acted`                    | Whether it has made a call other than pass.                                |
| `lastCall`                 | Its most recent call.                                                      |
| `lastBid`                  | Its most recent bid, and that rule's tag.                                  |
| `sinceOpening`             | Its calls after the opening bid.                                           |
| `sincePartnerEntered`      | Its calls after partner's first bid or double; none before that.           |
| `competed`                 | Its calls other than pass after the other side's first.                    |
| `partnerActedSince`        | Partner has bid, doubled or redoubled since this seat last did.            |
| `partnerBidSince`          | Partner has bid since this seat last bid, doubled or redoubled.            |
| `partnerBidSinceCall`      | Partner has bid since this seat's last call of any kind.                   |
| `ranFromDouble`            | Its most recent bid was made over a double of its own side's bid.          |

Per side: the suit it has agreed, the suits it has shown, the force it is
under, the question it awaits an answer to, its most recent bid, and which of
its seats acted first.

For the auction: the seat to call, the opening bid (its seat, the bid, its
tag), the standing bid and its seat, whether it is doubled, the passes since
the last call that was not one, how many calls in all, the last two calls other
than pass and who made them, and the flags rules have set.

## Open questions

- A call shows a suit when some term of its rule needs four or more cards in
  it, as `bidc` reads it. Whether it should instead be every hand that chooses
  the call holding four or more.
- Computing `shown` at run time takes every rule at the state over the
  universe. Whether generated code computes it per call, memoised by state, or
  reads it from a table of reachable states, is decided by measuring.
- What a call shows where offers ask about placement is projected onto
  classes, so later positions forget where the honours are. Whether to keep it
  by placement instead.
- A total over aces or kings puts a hand partner can hold nothing opposite
  on whichever side keeps the bound simplest, as `bidc` does. Such hands never
  occur, but they stay in what the call shows, and later bounds read them.
  Whether they should be left out of what a call shows instead.
- The emitted `when` beside the masks: kept for display and for consumers that
  do not hold the universe, or dropped.

## Progress

- [x] Lake project, toolchain pinned, `just bid prove`
- [x] `Spec`: suits, ranks, cards, hands, seats, sides, calls, auctions, legality
- [x] `Hands`: hand classes, metrics
- [x] `Hands`: ranges, terms, constraints, their meaning, conjoin and disjoin proved
- [ ] `Hands`: Universe exact
- [x] `Hands`: the universe as bitsets; a constraint's mask proved equal to its meaning
- [x] `Core`: forces and their lemmas
- [x] `Core`: the state as a fold, `step`, effects
- [x] `Core`: the state's legality and standing bid proved to agree with `Spec`'s auction
- [x] `Core`: guards, rules, systems; `choose` and `shown`
- [x] `Core`: partnership totals (`team-hcp` and the rest) in constraints, resolved against partner's bounds as `bidc` does
- [x] `Hands`: `team S`, `team-hcp` proved to hold exactly when this hand and partner's share are in range
- [x] `Hands`: a check, proved sound, that a resolved `team-aces` or `team-kings` agrees with the partnership's count for every hand partner can hold opposite
- [x] `Build`: the `cover` check proved to find hands exactly when some hand the deck allows, at some placement of its honours, takes no offer and there is no bare `else` (`coverGap_ne_zero`)
- [ ] `Hands`: `team-sp` proved like `team-hcp`; the ace and king check run at every position `Analysis` reaches
- [x] `Core`: `choose` proved to pick the best fitting offer, or else the catch-all; two calls proved to show no hand in common
- [x] `Surface`: lines, declarations, `replace`/`remove`/`extend`, `extends`, imports and `const`s; the program read is the one `bidc` reads, on every system (`bidc dump`)
- [x] `Surface`: constraints and `def`s read from their text; every fixed constraint in every system admits the classes `bidc`'s does (`bidc needs`)
- [x] `Surface`: call patterns and guards read from their text; every `on` guard, `if` and call in every system reads (`bidc guards`)
- [x] `Hands`: placements, and the metrics of where honours are (`top`, `ak`, `side-ak`); the placements of every class sampled are `bidc`'s (`bidc placements`)
- [x] `Core`: `choose` takes a hand's placement; `shown` projects back onto classes where offers ask about placement
- [x] `Surface`: the conditions and call classes as the prelude, `prelude/conditions.bid` and `prelude/classes.bid`; a guard binding variables becomes a core guard for each value of them
- [x] `Surface`: translation into `Core`: situations (one per value of their variables), `use` with arguments, `domain` and `trump`, rules by the side's fit
- [ ] `Surface`: a lemma for each feature's translation
- [ ] `Analysis`: reachable states; cover, overlap, one meaning, `else`, dead rules
- [ ] `Analysis`: equivalence of two systems
- [x] Same calls, and the same hands shown by each, as `bidc` at every position of random walks through `sayc`, `sayc-booklet`, `two-over-one` and `goren` (`bidc explain`), once `bidc`'s universe leaves out the classes no hand has
- [ ] The same on every position of each system
- [ ] Parity of the artifacts: Lean's `bidc` writes what the Python `bidc` writes, compared with `diff -r` on every system
  - [x] `graph.json` numbers its nodes in walk order (both compilers)
  - [x] Positions shared by `bidc`'s sharing key: the seat-relative shown hands, fits, suits, forces, questions, flags, the facts guards read, and the situation
  - [x] Each node's fields: call, display, `when`, promises, denies, why, convention, instruction, priority
  - [x] `when` from a constraint's terms, factored as `bidc` factors it
  - [x] Notes in constraints (`note "…"` or a quoted string) kept for `when`; identical on the `mini` fixture, the one source that writes one
  - [x] `build`: `graph.json`, `bids.json`, and `bids.db` through the `sqlite3` command; identical on `sayc-booklet` to `bidc`'s with the universe fix (`bids.db` by `.dump`: a SQLite file's header names the library that wrote it)
  - [x] The same on `sayc` and `goren`
  - [x] The same on `two-over-one`
  - [x] `bidc build` and `bidc export` take `bidc`'s command line (`--src`, `--no-colour`, `--jobs`; `--all`, `--system`, `--web`, `--shard-size`, `--no-db`, `--no-flat`, `--cap`, `--to`, `--create`, `--yes`, `--force`, `--rebuild`) and print its messages; `--web` files identical on `sayc-booklet` but for `source`, which names the export's fingerprint; the reader, sim and model tests pass with `BIDC` set to Lean's `bidc`
  - [x] `check`, and the report `build` and `export` print: gaps, sets without `cover` leaving hands, `cover` failures, `else` too narrow or overlapping, overlaps at equal priority, rules never chosen, `else` never needed, cuts at max depth, duplicate and unmeetable rules, ties between situations, tags no rule carries; the exit code 1 on errors, `--force` and `--strict`. Identical to `bidc check --jobs 1` on `mini`, `sayc-booklet`, `goren` and the 39 programs of `bidc`'s tests; source errors in its words and places, found eagerly (Decisions)
  - [x] The report on sets without `cover` names hands the seat can hold where hands are split by placement (`Universe.witnesses`); the Python `bidc` read its placement bits as class numbers there (`fast/check/t40`)
  - [x] `conform`: each system's `conformance/*.conf`, with `--system` and `-v`; identical to `bidc conform -v` on every system and on fixtures of each way a case fails, as fast (4.3 s on `sayc-booklet`). Only the positions along a case's auction are worked out, each step once, the checks only at the position a case asks about
  - [x] `explain`: identical to `bidc explain` on 22 auctions of `sayc-booklet` and `mini` (the opening position, opponents' calls, an ended auction, gaps, a call the system never makes), as fast, working out only the positions along the auction. `bidc explain` prints colour even with `--no-colour`; Lean's prints none then
  - [x] `stats`: identical on `mini` and every system
  - [x] `export --system` may repeat: those systems in `--all`'s layout, with a `systems.json` of them (bridgle exports `sayc` and `two-over-one` so); one `--system` as before
  - [x] `editor install|uninstall` (`--editor`, `--extensions-dir`, `--copy`): identical messages and results, link or copy, replaced or left alone; the link made with `ln -s`, which the standard library cannot make
  - [x] A term's atoms in `bidc`'s order (by metric, then suit) wherever a constraint is printed: `explain`, and `check`'s "the rule reads"
  - [x] The readers their own package, `bidreader` (`bid/reader/`: `db` for `sim` and `model`, `shards` for bridgle's table), reading only the export and `bridgetypes`; a `when` checked against a hand by `bidreader.when`, the twin of `runtime.ts`'s `matches` (the compiler's answers on every `when` the four systems export, 400 hands each)
  - [x] The Python compiler in `bid/python/`, to be deleted as one folder
  - [x] The reader's, `sim`'s and `model`'s tests export by running `bidc` as a program (`BIDC` names another)
  - [x] Those tests run with `BIDC` set to Lean's `bidc` (`just test` runs the reader's so)
  - [x] The TypeScript runtime and its conformance cases the reader's (`bidreader.runtime`, `python -m bidreader.runtime --out <dir> [--check]`), as nothing in them comes from the compiler: the constraints' `when`s written out in it, `conformance.json` unchanged; the `when`s of an export checked by Lean's `bidc` exporting `mini`
  - [x] The Python compiler removed (it is at commit 8820c78): its saved outputs are the expected outputs of the golden tests (`tests/golden`, `lake test`), the `mini` fixture in `tests/fixtures`; `just install` links the Lean `bidc` onto PATH; ARCHITECTURE.md describes the Lean modules
- [ ] Speed: `build` no slower than `bidc build`, wall-clock, on every system
  - [x] Constraint masks from per-metric masks; each position's offers worked out once; what each call shows by mask where offers do not ask where honours are
  - [x] `Mask.members`, a mask's set bits read a half at a time (`members_eq_membersFast`); `Mask.bounds` and `Mask.counts` over a mask's members
  - [x] `State.dealable` once per position, not four times (`Expansion.dealt` for the walk's gaps): `check` on `sayc-booklet` 9.19 s → 7.15 s
  - [x] `Mask.spread` by halving over the at-least masks (`lastTrue`), about 6 ANDs of masks for each end instead of one for every value; the greatest value kept in the metric's table (`Metric.top_eq`): `check` on `sayc-booklet` CPU 45 s → 40 s
  - [x] Masks from bits by 32-bit words (`Mask.word`, `testBit_fromBits`), not one bit at a time: `check` on `sayc-booklet` CPU 42.8 s → 36.0 s, peak memory 1.59 → 1.48 GB
  - [x] Each `on` set translated in its own task, joined in the order written: `check` on `sayc-booklet` wall 6.4 s → 5.5 s
  - [x] Terms no holdable class meets get no bits (`holdsBits_termBitsIn`); a class's honours made distinct through a hash set (`mem_once`)
  - [x] Where offers ask where honours are, a class takes the calls of the first class that reads alike off the tables (`pickBits_agree`), each honours worked out once and filed by its key (`callsInShared_contains`): `check` on `sayc-booklet` CPU 37 s → 32 s
  - [x] The pool spread over 65,536 maps, as a map threads share is copied on every change; the walk's positions, and those `lookahead` past them, worked out first (`walkPriority`): `check` on `sayc` 141 s → 102 s
  - [x] Where offers ask where honours are: each class's honours (`Honours`, the refined classes) built once, each term's bounds read as bits, only the honours bounds tested per refined class (`pickBits_eq`, `contains_callsAt`)
  - [x] The pool's slots spread over many maps, so workers do not wait for one another
  - [x] Where offers ask where honours are, each class tries only the offers with a term whose bounds it meets (`best_filter`)
  - [x] A node keeps its rule and needs, not its offer; the pool lets go of a position once the walk has read it
  - [x] Partner's bounds are read only where a rule totals partner's hand with the seat's (`Needs.resolve` takes them unread)
  - [x] A pool of positions: each position's offers and shown hands a task, the tree built in one thread from them
  - [x] Situations by dispatch: each clause of their guards evaluated at most once per position (`tiersIn_eq`)

  Both on one machine (10 cores, 16 GB), one system at a time (`bidc --src systems/<id> build`),
  memory as the peak: for `bidc` the resident memory of every process summed (a floor, as it
  leaves out memory the system has compressed or swapped), for Lean its peak footprint:

  | System         | `bidc` wall | `bidc` CPU | `bidc` memory | Lean wall | Lean CPU | Lean memory |
  | -------------- | ----------- | ---------- | ------------- | --------- | -------- | ----------- |
  | `sayc-booklet` | 18.6 s      | 55 s       | 1,840 MB      | 8.6 s     | 35 s     | 1,307 MB    |
  | `goren`        | 34.7 s      | 141 s      | 2,969 MB      | 24.6 s    | 166 s    | 1,613 MB    |
  | `sayc`         | 168 s       | 871 s      | 5,951 MB      | 157 s     | 365 s    | 5,099 MB    |

  `check` (`bidc --src systems/<id> --no-colour check`; `bidc` with its default
  workers, memory its main process's peak footprint only, so a floor):

  | System         | `bidc` wall | `bidc` CPU | `bidc` memory | Lean wall | Lean memory |
  | -------------- | ----------- | ---------- | ------------- | --------- | ----------- |
  | `sayc`         | 116 s       | 786 s      | 6,083 MB      | 102 s     | 5,385 MB    |
  | `two-over-one` | 120 s       | 798 s      | 6,465 MB      | 121 s     | 5,430 MB    |

  Lean's measured with another VM busy on the machine (load 3 to 8).
- [x] `Mask.spread` proved against the classes in the mask: every class in it between its two ends, some class at each (`spread_spec`), none for no class (`spread_eq_none`)
- [ ] `Mask.counts`, `Mask.bounds` and `Team.count` proved against a definition over the classes in the mask
- [ ] `Lower` and `Emit`: TypeScript, Python, Rust
- [ ] Generated code used by bridgle, `sim` and `model`
