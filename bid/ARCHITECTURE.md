# How bidc works

`README.md` is for people writing a system: the `.bid` language and what the
compiler outputs. This file is for people changing the compiler: how the code
is laid out, and the words the code uses. Module docs use these words
without explaining them again. `DESIGN.md` records the decisions behind it.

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
                          Write     graph.json, bids.json, bids.db, shards
```

The reader (`reader/`, Python) reads an export and bids a dealt hand; it shares
no code with the compiler. `Cli` is the `bidc` command, `Main.lean` its entry
point.

## The modules

| Folder         | What it does |
| -------------- | ------------ |
| `Bid/Spec/`    | Bridge itself: seats, suits, ranks, cards and hands, calls, auctions and when they are over. The meanings the rest is proved against. |
| `Bid/Hands/`   | Hands and sets of hands: hand classes, the universe of them, metrics, constraints and their masks, honours and placements, partnership totals. Knows nothing about rules. |
| `Bid/Core/`    | What a system is and does: the auction state (`State`), guards (`Guard`), forces (`Force`), rules, situations and what a system offers at a state (`Rule`), the most specific situation (`Best`, `Dispatch`). |
| `Bid/Surface/` | Reading `.bid` text: lines (`Lines`), declarations into a `Program` (`Syntax`, `Decl`), a system from disk with its imports and the prelude (`Load`), constraints and guards (`Constraint`, `Guard`), and translating a program into a core `System` (`Translate`). |
| `Bid/Build/`   | Compiling: the walk and its graph (`Graph`), the checks at each position (`Check`), the pool of tasks the walk shares work through (`Shards`), and writing a graph out (`When`, `Json`, `Write`, `Web`, `Sha256`). |
| `Bid/Cli/`     | The command line, one module per command or two (`Export` for `build`, `export` and `check`; `Explain` for `explain` and `stats`). |

`Spec` imports nothing else; `Hands` only `Spec`; `Core` only those two.
`Surface` builds a `Core.System` and never sees the graph; `Build` takes a
`System`, and of `Surface` uses only how messages quote a name
(`Surface.pyQuote`). `prelude/` holds the `.bid` every system is
read on top of: the call classes and conditions.

Tests are golden (`tests/`): `tests/golden/<suite>/<group>/<case>/` holds a
`bidc` command line and what it must print, and `tests/Run.lean` runs them.
`tests/fixtures/mini` is the small system the tests compile. The proofs are in
the modules beside what they prove.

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

**Tag.** A rule's trailing `@name`: the convention it belongs to, exported as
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

**`when`.** A constraint as JSON in an export (`bridgetypes.when.When`). The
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
