# How bidc works

`README.md` is for people writing a system: the `.bid` language and what the
compiler outputs. This file is for people changing the compiler: how the code
is laid out, and the words the code uses. Module docstrings use these words
without explaining them again.

## The pipeline

```
systems/<id>/*.bid  ───►  lang      read the text into a Program
                              │
                              ▼
                          expand    walk every auction the system reaches;
                              │      at each position, pick the rules that apply,
                              │      check them, and record each call as a node
                              ▼
                          Graph     the nodes, shared where positions are equal
                              │
                              ▼
                          export    graph.json, bids.json, bids.db, shards
                              │
                              ▼
                          bidding   read an export and bid a dealt hand
```

`conform` checks a compiled graph against a system's written agreements
(`systems/<id>/conformance/`). `cli` is the `bidc` command, one module per
subcommand.

## The packages

| Package           | What it does                                                                              |
| ----------------- | ----------------------------------------------------------------------------------------- |
| `core/lang/`      | Reads `.bid` text: lines and locations, declarations, constraints, `on` guards. Knows nothing about compiling. |
| `core/hands/`     | Hands and sets of hands: hand classes, the universe of them, metrics, constraints and their masks. Knows nothing about auctions. |
| `core/`           | Compiling: the auction state (`state.py`), the conditions a guard can test (`conditions.py`), matching guards to the state (`matcher.py`), choosing a position's situation (`dispatch.py`), the walk (`expand.py`), the checks at each position (`proofs.py`, over a `universe.py`), what the walk notes for its end-of-run reports (`records.py`), the compiled graph (`graph.py`), and splitting the walk across processes (`parallel.py`). |
| `export/`         | Writing a `Graph` out in each format, and the TypeScript runtime with its conformance cases. |
| `bidding/`        | Bidding a hand from an export.                                                            |
| `cli/`            | The command line.                                                                         |

`hands` imports nothing else from bidc, and `lang` imports only `hands`; neither
imports the compiler modules in `core/`. Tests sit in a `tests/`
folder beside the code they test; `bidc/tests/` holds what spans packages, and
the `mini` fixture system they compile.

## Words

**System.** A directory under `systems/`: its `.bid` files, any modules
under `conventions/` they import, and the system it `extends`, if any, read
first. `lang` reads one into a `Program` (`lang/program.py`).

**Declaration.** A line at the left margin of a `.bid` file and what is
indented beneath it: `system`, `import`, `def`, `const`, `block`, `ladder`, `open`, `on`,
`replace` wrapped round one of these to swap an imported one, `extend`
wrapped round an `on` to add rules to an imported one, or `remove` wrapped
round an `on` to drop an imported one. `lang/decl.py`
reads each into the `Program`.

**`def`.** A named constraint, `def balanced  short 2+, …`, used by name in
other constraints.

**`const`.** A named number, `const game 25`, written `{game}` in a rule. The
loader fills each in once the whole system is read (`Program.fill_consts`),
after every `replace`, so a system that extends another can change it.

**Rule.** One call and what the system says about it: the hands it needs (its
constraint, written after the call), what it shows, why, and its priority.
`CallRule` in `lang/call_rule.py`.

**Attribute.** What a rule says besides its call and constraint: `shows`,
`why`, `priority`, `forcing`, `if`, …, inline after the constraint or on the
lines beneath. Each is defined once in `lang/attributes.py`. A prose attribute
(`shows`, `why`) takes the rest of its line, and only it may wrap.

**Rule set.** A named group of rules: a `block` (fixed), a `ladder`
(parameterised, such as `raise(T)`), the openings (`open`), or an `on` set.
`RuleSet` in `lang/rule_set.py`. A `use` line in one brings in another's rules,
its parameters bound: `use raise(T=H)`.

**Situation.** An `on` set's guard, such as `responder, partner-opened 1NT,
uncontested`. At each position the compiler matches every guard against the
state (`matcher.py`) and uses the most specific one that holds. A `fallback`
situation applies only where no other does. A `partial` situation leaves the
hands it gives no call to the `fallback` that matches the same position: its own
calls rank first, then the fallback's, then one catch-all, its bare `else` or
the fallback's. A call it has is its own; the fallback's rule for it is left
out.

**Condition.** One clause of a guard: `partner-opened 1-major as M`. Each is
defined once, by its words and the test that answers it (`conditions.py`), in
`matcher.py`. A rule's `if` uses the same conditions, less those that bind, and
comparisons (`{M} != H`). A condition can bind a variable (`as M`) that the
set's rules then use as `{M}`.

**Call class.** A kind of bid a condition names by its level and strain:
`1-major`, `2C`, `notrump` (`lang/call_classes.py`). A condition names a
meaning by a rule's tag instead: `partner-opened @weak-two` holds for the bids
made by rules tagged `@weak-two`.

**Tag.** A rule's trailing `@name`: the convention it belongs to, exported as
`conventionId`. The state records a call's tag only when some guard or `if`
names it, so a tag nothing reads keeps no two positions apart.

**Position.** A point in an auction, as a rule sees it: the `State` in
`state.py`. Who is to call, what each seat has shown, the standing contract,
forces, the fit. Never the literal sequence of calls.

**Node.** One call at one position, in the compiled graph: the call, the hands
it shows, its prose, and the positions after it. `OutNode` in `graph.py`.

**Sharing.** Two positions with the same `State.key()` have the same future,
so they get one subtree, reached from both. A node's id is a hash of its
position's key and its call, so equal nodes have equal ids in every process and
every run. That is what makes the graph a DAG, and what lets `parallel.py`
merge work from separate processes.

**Job.** The part of the graph one walk compiles: everything below the
position an auction leads to, up to a node budget, past which positions are
left to jobs of their own. `Job` in `expand.py`; `parallel.py` runs jobs in
worker processes and merges them.

**Hand class.** A shape, an HCP count, and how many aces and kings: every real
hand belongs to exactly one. `HandClass` in `hands/models.py`. The **universe**
is every hand class some real hand has (`hands/masks.py`).

**Mask.** A set of hand classes, as an `int` with one bit per class in the
universe. Every check on rules is arithmetic on masks.

**Metric.** A number measured on a hand: HCP, a suit's length, support points
for a trump suit. One class per metric in `hands/metrics.py`.

**Constraint.** The hands a rule needs, such as `hcp 15-17, balanced`: an OR of
terms, each an AND of bounds on metrics (`hands/constraints/`). It has a mask,
for checking, and a `when`, for export. The two are made from the same parts,
so they say the same thing.

**`when`.** A constraint as JSON in an export (`bridgetypes.when.When`). A
bidder reads it back (`Constraint.from_json`) and checks a hand with the same
code the compiler proved the rule with: a real hand by its class, and by where
its top honours are (`Placement`).

**Refined universe.** The universe a hand class lives in says how many aces and
kings a hand has, not which suits they are in. A position whose rules ask which
suit an honour is in (`top`, `ak`, `side-ak`) is checked over a `Local`
instead: the hand classes that can reach that position, each split by which of
the ace, king and queen each suit holds (`hands/honours.py`). `Universe` in
`universe.py` is whichever one a position is checked over.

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
