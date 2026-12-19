# How bidc works

`README.md` is for people writing a system: the `.bid` language and what the
compiler outputs. This file is for people changing the compiler: how the code
is laid out, what is proved and what is tested, the decisions behind it, and
the words the code uses. Module docs use these words without explaining them
again.

`bidc` is written in Lean 4 (`lean-toolchain`), with only Lean's standard
library. `lake build` builds it and checks every proof in it.

## The pipeline

```
systems/<id>/*.bid  ───►  Surface   read the text into a Program, then
                              │      translate it into a core System
                              ▼
                          Build     walk every auction the system reaches;
                              │      at each position, offer the rules that
                              │      apply, check them, and record each call
                              ▼
                          Graph     the nodes, shared where positions are equal
                              │
                              ▼
                          Write     graph.json, bids.json, bids.db

  core System  ───►  Lower     the system as its decision table, table.json
                        │
                        ▼
                     Emit      <id>.py and <id>.ts: a class, Sayc, extending
                               the language's System (bidreader.bidder,
                               bidder.ts) and holding the table; an index of them
```

`reader/` holds `System` in Python (`bidreader.bidder`) and TypeScript
(`ts/bidder.ts`), which the emitted modules extend; it shares no code with the
compiler. `Cli` is the `bidc` command, `Main.lean` its entry point.

## The modules

| Folder         | What it does |
| -------------- | ------------ |
| `Bid/Spec/`    | What everything means, written to be read: bridge itself (`Bridge`: seats, suits, ranks, cards and hands, calls, auctions), hand classes, their universe, metrics, what a constraint admits, sets of classes as masks and partnership totals as written (`Hands`), the auction state, guards, forces, reachable states, and rules, situations and systems, which situations apply, which offer a hand takes and the state after a call (`Language`), and what a system does at a state, down to the call a hand makes (`System`). |
| `Bid/Hands/`   | Sets of hands at speed: masks, the tables they are built from, bounds, a seat's range, partnership totals, honours; each proved against `Spec` (`…Lemmas`), and where `Spec`'s readable definition is what runs, swapped for the fast one by a `@[csimp]` theorem (`Range`). |
| `Bid/Core/`    | What a system offers at a state, at speed: the offers, choices and shown hands (`Rule`), the most specific situation (`Dispatch`); `SystemLemmas` proves them to be `Spec.System`'s. |
| `Bid/Surface/` | Reading `.bid` text: lines (`Lines`), declarations into a `Program` (`Syntax`, `Decl`), a system from disk with its imports and the prelude (`Load`), constraints and guards (`Constraint`, `Guard`), and translating a program into a core `System` (`Translate`). |
| `Bid/Build/`   | Compiling: the walk and its graph (`Graph`), the checks at each position (`Check`), the pool of tasks the walk shares work through (`Shards`), and writing a graph out (`When`, `Json`, `Write`). |
| `Bid/Lower/`   | A system as data: its decision table (`Table`), proved to read back as the system, and the Python and TypeScript modules that hold it (`Emit`). |
| `Bid/Cli/`     | The command line, one module per command or two (`Export` for `check`, `build` and `emit`; `Explain` for `explain` and `stats`). |

`Spec` is what the rest is proved against; `Hands` and `Core` implement it.
A module's proofs are beside it, or in `…Lemmas.lean` beside it when long.
`Surface` builds a `Core.System` and never sees the graph; `Build` takes a
`System`, and of `Surface` uses only how messages quote a name
(`Surface.quoted`). `prelude/` holds the `.bid` every system is
read on top of: the call classes and conditions.

Tests are golden (`tests/`): `tests/golden/<suite>/<group>/<case>/` holds a
`bidc` command line and what it must print, and `tests/Run.lean` runs them.
`tests/fixtures/mini` is the small system the tests compile. The proofs are in
the modules beside what they prove.

## What a system means

`Spec` defines the language; everything else implements it. A `.bid` program
means the core `System` that `Surface.translate` gives: the translation is the
definition of the `.bid` language, so there is no separate meaning to prove it
against. Every `.bid` file reduces to this:

```
Rule      := { guard, call, needs, priority, effects, meaning }
Situation := { guard, specificity, fallback, partial, domain, rules }
System    := { root : Situation, situations, maxDepth }
```

- A **guard** is a boolean expression over observations of the state: who
  opened and with what, each seat's last bid and its tag, counts of calls, the
  standing contract, each side's fit, force and question awaited, flags. Every
  condition a `.bid` guard writes is a definition over them in a prelude file.
- **Needs** are a constraint, which may read partner's shown hands, so they
  mean a set of hands at a state.
- **Effects** are what a call does to the state besides showing hands: the
  force it places, the question it asks, the suit it agrees or shows, the
  flags it sets, its tag.
- A **meaning** is the prose: `shows`, `denies`, `why`, `alias`. It has no
  effect on which call is chosen.

A system's meaning is three functions:

```
choose : System → State → Hand → Option Rule    -- the applicable rule of highest priority
step   : System → State → Call → State          -- the state after a call
shown  : System → State → Call → Set Hand       -- { h | choose s h makes the call }
```

`step` narrows the caller's shown hands by `shown`, applies the rule's
effects, and appends the call, so what a call shows is defined once, by
`choose`. `System.bidAfter` replays an auction by `step` and picks at its end:
the best offer the hand fits, else the catch-all. It is what `bidc bid` runs
and what the generated systems compute; where `choose` gives a call,
`bidAfter` gives the same (`System.bidAfter_of_choose`).

Each surface feature translates into core rules:

| Feature            | Translates to |
| ------------------ | ------------- |
| `on` situation     | A core situation for each value of the variables its guard binds, its rules' text filled in with them. |
| most specific wins | `System.tiers`: the situation with the most clauses whose guard holds; the first written among equals. |
| `fallback`         | A situation that applies only where no other does. |
| `partial`          | Its rules in the first tier, the matching fallback's in the second; a call the first tier has is its own. |
| `block`, `use`     | The block's rules, spliced in. |
| `ladder`, `use(T=H)` | The ladder's rules with its parameters substituted. |
| `extend`, `remove`, `replace` | Edits to the set of declarations, applied before translation. |
| `const`            | Substitution, after every `replace`. |
| `else`             | A bare `else`: a catch-all rule. With needs of its own: a rule marked `isElse`, which the checks hold to exactly what its siblings leave. |
| `cover`            | The situation's `cover`, which the checks hold. |

### The state

Per seat, by its place at the table:

| Field                      | What it is |
| -------------------------- | ---------- |
| `shown`                    | The hands its calls have shown, as a mask. |
| `calls`                    | How many calls it has made, passes included. |
| `acted`                    | Whether it has made a call other than pass. |
| `lastCall`                 | Its most recent call. |
| `lastBid`                  | Its most recent bid, and that rule's tag. |
| `sinceOpening`             | Its calls after the opening bid. |
| `sincePartnerEntered`      | Its calls after partner's first bid or double; none before that. |
| `competed`                 | Its calls other than pass after the other side's first. |
| `partnerActedSince`        | Partner has bid, doubled or redoubled since this seat last did. |
| `partnerBidSince`          | Partner has bid since this seat last bid, doubled or redoubled. |
| `partnerBidSinceCall`      | Partner has bid since this seat's last call of any kind. |
| `ranFromDouble`            | Its most recent bid was made over a double of its own side's bid. |

Per side: the suit it has agreed, the suits it has shown, the force it is
under, the question it awaits an answer to, its most recent bid, and which of
its seats acted first.

For the auction: the seat to call, the opening bid (its seat, the bid, its
tag), the standing bid and its seat, whether it is doubled, the passes since
the last call that was not one, how many calls in all, the last two calls other
than pass and who made them, and the flags rules have set.

## What is proved, and what is tested

`lake build` checks every theorem; there is no `sorry`. A concrete case too
large for the kernel, such as the size of the universe, is proved with
`native_decide`, which trusts Lean's compiled code. The [documentation](https://madschade.github.io/bridge/bidc/) shows every
file of the compiler on one map, coloured by how much of it is proved, with
each declaration's statement and source, the theorems about it, and what each
main theorem's proof uses; `just proofs` writes its data (`ProofMap.lean`).

| What | How |
| ---- | --- |
| `Hands` and `Core` compute `Spec` | Theorems beside each fast form (`…Lemmas`); `Core/SystemLemmas` proves the offers, shown hands, states and `bidAfter` to be `Spec.System`'s (`bid_eq`). |
| The checks | Each decides its property, and a theorem says so (below). A walk reporting no error is of a system that covers and is unambiguous, both stated from `Spec` alone (`Spec/Checked`: `Covers`, `Unambiguous`; `Build/Sound`: `check_sound`): wherever a `cover` set applies, every hand the seat can be dealt gets a call, and no such hand fits two offers of one tier and priority. |
| The graph | Each node is an offer `Spec` makes at a position the walk reaches, and each child an offer at the position after its call (`Build/NodeLemmas`). The pool's expansions are checked against the slot asked for, so the graph rests on the check, not on the pool's order. |
| The `when` written out | Holds for exactly the hands its constraint does, under `When.admits`, which the runtimes' `matches` follows key for key (`Build/WhenLemmas`). |
| JSON | `Json.render` is total, and each string it writes reads back as itself (`Build/JsonLemmas`). |
| The decision table | Read back, it is the system (`System.ofTable_table`). |
| `.bid` text, translation | The translation defines what a file means (above), so it is trusted, not proved. Text in the forms the printer writes reads back as what was written (`Surface/PrintFile`: `parseProgram_entries`), and `translate` gives the system a program's sets describe (`Surface/TranslateLemmas`: `translate_ok`). That a file is in those forms, and that a system means what its source intends, is tested: golden tests (`tests/`) and each system's `.conf` cases (`bidc conform`). |
| `System` in Python and TypeScript, the emitted modules | Tests, not proofs: `just runtimes <id>` holds both to `bidc bid` on cases drawn from every position; `test_bidder_calls.py` holds `calls` to `bidc build`'s tree; `test_emit.py` holds the emitted modules to the table they hold. |
| Scheduling | The pool's queue (`Build.Graph.queue`) is `partial` `IO`; what it computes is checked, not when. |

The properties the checks decide:

| Property         | Statement |
| ---------------- | --------- |
| Cover            | For each situation marked `cover`, at every reachable state it applies at, every dealable hand gets a rule. |
| No overlap       | At every reachable state, no hand meets two rules of the same, highest, priority with different calls. |
| One meaning      | Two rules that make the same call at the same state have the same effects. |
| Exact `else`     | An `else` rule's needs are the hands its siblings leave. |
| No dead rule     | Every rule is chosen for some hand at some reachable state. |
| Sharing          | Two states equal on every observation the guards read, and on shown hands and effects, choose alike. |
| Universe exact   | A hand class is in the universe exactly when some hand has it. |

## Execution

The `Spec` definitions are written to be read: a constraint holds of one
class, a call is chosen for one hand. The compiler runs faster forms, each
proved equal to its definition:

- **The universe as columns.** For each metric, each class's value in one flat
  array; for each metric and value, the mask of classes with at least that
  value. A constraint's mask is AND and OR of those masks.
- **Work over a mask's members.** A mask is read into its members once, a
  machine word at a time; bounds and spreads read the columns at those members
  only.
- **What each call shows, by mask operations.** Each offer's hands, less those
  an offer that beats it takes (`bestMasks`).
- **Honours read once per class.** Where offers ask where honours are, each
  class's honours (the refined classes, 2,116,496 of them) are worked out
  once; only a term's bounds on where honours are are tested per placement.
- **A pool of positions.** What a position offers and what each call shows
  depend only on its key and situation; each is a task, run when a core is
  free. The walk runs in one thread and reads each position from its task, so
  the tree is the one a walk in one thread builds.
- **Each clause once.** A guard's clauses are kept once each, and at a
  position each is evaluated the first time a guard needs it (`Dispatch`,
  `tiersIn_eq`).

| Definition                          | Faster form | Theorem |
| ----------------------------------- | ----------- | ------- |
| `Constraint.mask`                   | AND, OR and XOR of per-metric at-least masks, built once | `Constraint.fastMask_eq` |
| `shownIn`, once per call            | every class's calls in one pass, each call's hands read off it | `shownOf_callsIn` |
| `pickClass` with no placement asked | each offer's needs read as bits | `pickPlain_eq` |
| `pick` at every placement           | a class takes the calls of the first class that reads alike off the tables, each honours worked out once | `pickBits_agree`, `callsInShared_contains` |
| `shownIn` where no offer asks where honours are | `best` over masks | `testBit_bestMasks`, `shownPlain_eq`, `shownBy_eq` |
| `Mask.members`                      | a mask's set bits read a half at a time | `members_eq_membersFast` |
| `Mask.toBits`                       | pieces appended onto one array | `toBits_eq_toBitsFast` (`csimp`) |
| `placements`                        | each shape's placements built once | `placements_eq_placementsKept` (`csimp`) |

A `@[csimp]` theorem makes the compiler run the faster form wherever the
definition is used. Tables over the universe are lazy (`Thunk`), so a run
builds only those it reads. Proofs never evaluate the universe: a lookup is
proved for any table whose entries are right, and the table is shown to be one.

## Generated systems

`bidc emit` writes each system as a Python and a TypeScript module, as `protoc`
compiles a `.proto`: a class named for the system, `Sayc` for `sayc`, extending
its language's `System` and holding the system's decision table (`Lower.Table`,
`Lower.Emit`): as a string in TypeScript, in a file beside the module in
Python, which would take tens of megabytes to compile as one. Each language
gets an index of them, which imports a system's module only when the system is
loaded. `System`, written once per
language in `reader/`, reads the table: the state and `step`, the offers at a
state, what each call shows over the universe, and the pick. It replays the
auction from the start and picks at the end, as `System.bidAfter` does; every
call is replayed, the other side's calls the system never makes too, so it
keeps bidding after them. It answers `bid(auction, hand)`, `calls(auction)` (each
call it makes there with its `when`, text and priority: the children of the
tree's node) and `hasCalls(auction)`. Consumers (bridgle, its table Worker,
`sim`, `model`) import the modules and read no compiler output; the tree
(`graph.json`, `bids.json`, `bids.db`) is for analysis and debugging.

## Decisions

- **Lean 4, the standard library only.** Pinned in `lean-toolchain`. Mathlib
  and Batteries are added only when a proof needs them.
- **Masks are the shown hands at run time.** `System` holds shown hands as
  bitsets over the universe, the representation the proofs use.
- **Forces fixed in `Core`.** How an obligation passes from call to call (a
  game force lasts until game; an invitation at game invites nothing) is one
  function, with a lemma per case, the same for every system.
- **The state is a fold over the calls.** Its fields are fixed in `Core`, and
  each call updates them. A guard reads only the state, so two auctions that
  reach the same state have the same future.
- **Conditions and call classes are a standard library,** written in `.bid`'s
  own syntax in `prelude/` and read before every system. A system that
  declares one of the same name writes `replace`. Clauses are joined with `,`
  (and) and `|` (or), negated with `not`, compared with `=`, `!=`, `<`, `<=`,
  `>`, `>=`, tested with `in`, and bound with `as`; a field is reached with
  `.`, in kebab-case.

  ```
  condition partner-opened C as M
    opening.seat = partner, opening.bid in C, opening.bid.strain as M

  condition uncontested  not them.acted
  ```
- **Core guards have no variables.** A rule whose guard binds a variable
  becomes one core rule for each value, the binding written as a comparison.
- **A hand is its class and its placement.** The placement is which of the
  ace, king and queen each suit holds. A constraint with no bound on placement
  is met alike at every placement (proved), so only a position whose offers
  ask about placement splits classes by it. There, what a call shows is
  projected back onto classes: a class shows every call one of its placements
  chooses.
- **Source errors are found eagerly.** Every rule is read before the walk, so
  a problem with what a rule or a guard says is reported whether or not an
  auction reaches it, at its `file:line`, and the compile goes on. A
  constraint that cannot be read only for some agreed suit, or only for some
  value of a situation's variables, is reported where the walk meets its rule,
  with the auction.

## Words

**System.** A directory under `systems/`: its `.bid` files, any modules
it imports, and the system it `extends`, if any, read first. `Surface.Load`
reads one into a `Program`, and `Surface.Translate` turns that into a
`System` (`Core.Rule`): its root situation, its situations, and its depth.

**Declaration.** A line at the left margin of a `.bid` file and what is
indented beneath it: `system`, `import`, `def`, `const`, `block`, `ladder`,
`open`, `on`, `replace` wrapped round one of these to swap an imported one,
`extend` wrapped round an `on` to add rules to an imported one, or `remove`
wrapped round an `on` to drop an imported one. `Surface.Decl` reads each into
the `Program`.

**`def`.** A named constraint, `def balanced  short 2+, …`, used by name in
other constraints.

**`const`.** A named number, `const game 25`, written `{game}` in a rule. The
loader fills each in once the whole system is read (`Program.fillConsts`),
after every `replace`, so a system that extends another can change it.

**Rule.** One call and what the system says about it: the hands it needs (its
constraint, written after the call), what it shows, why, and its priority.
`Rule` in `Core.Rule`.

**Attribute.** What a rule says besides its call and constraint: `shows`,
`why`, `priority`, `forcing`, `if`, …, inline after the constraint or on the
lines beneath. A prose attribute (`shows`, `why`) takes the rest of its line,
and only it may wrap (`Surface.Lines`).

**Rule set.** A named group of rules: a `block` (fixed), a `ladder`
(parameterised, such as `raise(T)`), the openings (`open`), or an `on` set. A
`use` line in one brings in another's rules, its parameters bound:
`use raise(T=H)`.

**Situation.** An `on` set's guard, such as `responder, partner-opened 1NT,
uncontested`, with its rules: `Situation` in `Core.Rule`. At each position the
compiler tests every guard against the state and uses the most specific one
that holds (`Core.Best`, `Core.Dispatch`). A `fallback` situation applies only
where no other does. A `partial` situation leaves the hands it gives no call to
the `fallback` that matches the same position: its own calls rank first, then
the fallback's, then one catch-all, its bare `else` or the fallback's. A call
it has is its own; the fallback's rule for it is left out.

**Condition.** One clause of a guard: `partner-opened 1-major as M`. Each is
declared once, in `prelude/conditions.bid` or a system's own, by its words and
the guard it stands for; `Surface.Guard` reads the clause into a `Guard`
(`Core.Guard`). A rule's `if` uses the same conditions, less those that bind,
and comparisons (`{M} != H`). A condition can bind a variable (`as M`) that the
set's rules then use as `{M}`: the set becomes one situation for each value.

**Call class.** A kind of bid a condition names by its level and strain:
`1-major`, `2C`, `notrump` (`prelude/classes.bid`). A condition names a meaning
by a rule's tag instead: `partner-opened @weak-two` holds for the bids made by
rules tagged `@weak-two`.

**Tag.** A rule's trailing `@name`: the convention it belongs to, written out as
`conventionId`. The state records a call's tag only when some guard or `if`
names it, so a tag nothing reads keeps no two positions apart.

**Position.** A point in an auction, as a rule sees it: the `State` in
`Core.State`, a fold over the calls. Who is to call, what each seat has shown,
the standing contract, forces, the fit. Never the literal sequence of calls.
`Core.Agree` proves the state's view of the auction is the auction's.

**Node.** One call at one position, in the compiled graph: the call, its rule,
the hands it needs there, and the nodes after it. `Node` in `Build.Graph`.

**Sharing.** Two positions with the same sharing key (`Key` in `Build.Graph`)
have the same future, so they get one subtree, reached from both. The key is
what rules can read of a position, counted from the seat to call, and its
situation. That is what makes the graph a DAG.

**Expansion.** What a position offers and the states after its calls,
worked out once per key and situation in a pool of tasks (`Build.Shards`),
while the walk itself runs in one thread and reads each expansion in turn, so
the graph is the one a walk in one thread builds.

**Hand class.** A shape, an HCP count, and how many aces and kings: every real
hand belongs to exactly one. `HandClass` in `Hands.Class`. The **universe**
is every hand class some real hand has, in a fixed order (`Hands.Universe`).

**Mask.** A set of hand classes, as a natural number with one bit per class in
the universe (`Hands.Mask`). Every check on rules is arithmetic on masks.
`Hands.Table` builds them fast from tables, proved equal to the plain
definition.

**Metric.** A number measured on a hand: HCP, a suit's length, support points
for a trump suit (`Hands.Metric`).

**Constraint.** The hands a rule needs, such as `hcp 15-17, balanced`: an OR of
terms, each an AND of bounds on metrics (`Hands.Constraint`). It has a mask,
for checking, and a `when` (`Build.When`), for export. A rule's needs can read
partner's bounds (`team-hcp 25+`, `Hands.Team`), so they become a constraint
only at a position (`Needs.resolve`).

**`when`.** A constraint as JSON, as `bidc` writes it (`bridgetypes.when.When`). The
reader checks a hand against it by the same rules, kept to them by its
conformance cases (`reader/src/bidreader/runtime.py`).

**Refined universe.** The universe a hand class lives in says how many aces and
kings a hand has, not which suits they are in. A position whose rules ask which
suit an honour is in (`top`, `ak`, `side-ak`) is checked over its refined
universe instead: the hand classes that can reach that position, each split by
which of the ace, king and queen each suit holds (`Hands.Placement`,
`Hands.Honours`). `Universe` in `Build.Check` is whichever one a position is
checked over.

**Shows.** The hands a call can be made with: its rule's constraint, less the
hands a higher-priority call at the same position takes. Each seat's `shown` in
the state is everything its calls have shown, ANDed.

**Priority.** Which call wins when a hand fits more than one. Higher wins.

**Cover.** A rule set that says `cover` must give a call to every hand that can
reach the position. `else` marks the rule that takes whatever the others leave.
The compiler reports the hands left over, as examples, when cover fails.

**Overlap.** Two calls at one position with the same priority that both fit some
hand. Reported as an error: the order rules are written in is not a bidding
rule.

**Gap.** A position no situation describes. The walk stops there and `bidc
check` lists it, with an example auction, as a situation still to write.
