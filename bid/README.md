# bidc — a compiler for bridge bidding systems

A bidding system is written as rules in `.bid` files under `systems/<id>/`.
`bidc` compiles them into the bidding graph, and **proves** the system is
complete while doing it. One directory per system, matching the app's `systems/`
registry, so adding Precision or 2-over-1 means adding a directory.

## Install

```sh
just install           # puts `bidc` on your PATH (uv tool, editable); `just bid install` from the repo root
just uninstall
just editor-install    # .bid syntax highlighting (vscode, cursor, insiders, vscodium)
```

The install is editable on purpose: `bidc` reads `systems/` from this checkout,
so `.bid` edits take effect without reinstalling, and any consumer can run
`bidc export` from its own directory.

## Develop

```sh
just check             # compile and report; non-zero exit on any error
just build             # compile and write out/
just explain 1H-P-1S
just stats
just test
```

## Why a compiler

The previous corpus was 9,865 path-keyed JSON rows. Three things made it
unmaintainable, and all three are structural rather than a matter of effort:

| | |
|---|---|
| **4,332 rows (44%)** were content-free `(pass)` layers, existing only to keep seats aligned | mechanics, not knowledge |
| only **1,013 distinct** `(display, promises, why)` triples across 9,865 rows | shared structures were physically copied under every occurrence |
| every node restated its seat's whole constraint conjunction | so a contradiction four levels deep was invisible until an audit found it |

None of that is fixable by writing the rows more carefully. The fix is to write
each *rule* once and let a compiler produce the rows.

## The model

At any position, the laws of bridge permit a fixed set of calls — after `1H`
`Pass`, exactly 33. The compiler walks forward from the deal, asks
`legal_calls()` what is permitted, and asks the rules what each one *means*. A
hand with no answer is a compile error, so comprehensiveness is a property of the
algorithm rather than a claim about how carefully someone typed.

**The graph holds only the calls the system makes.** Of those 33 legal calls,
SAYC produces 11. The other 22 are not nodes: a call no hand produces is not part
of the system, and putting it in the graph would mix the system up with its
complement. Explaining one is a *rule*, not a node — see `wrong.json` below.

**One valid call per hand, not per position.** A position branches because the
*hand* varies, not because the system is undecided. The 11 calls SAYC produces
after `1H` `Pass` partition hand space between them, and two obligations make
that exact:

- `cover` — every hand that can be dealt here matches **at least one** call
- disjointness — at equal priority, **at most one** call matches any hand

Together: exactly one. Both are proved by exhaustive evaluation over the 560
shapes × 38 HCP values = **21,280 hand classes**, as bitsets. No solver, no
sampling, and a failure prints witness hands:

```
10-openings.bid:15: error: `cover` fails in root '__root__': 36 of 21280
reachable hand classes match no call here
     at: (root)
   hint: uncovered examples: 5-4-2-2 15hcp, 5-4-2-2 16hcp, 5-4-2-2 17hcp
         add a branch for them, or widen a range
```

The other obligations:

- **satisfiable** — a call's promise, conjoined with everything that seat has
  already shown, must admit a hand. A hand does not change during an auction, so
  a rebid cannot promise what the opening denied. *(The old corpus audited this
  as D2, after the fact.)*
- **`else`** — a rule marked `else` must be *exactly* what its siblings leave
  over. This is the obligation that carries weight where `cover` goes vacuous:
  `pass` claims every hand, so totality there proves nothing, but "pass is
  precisely the hands no opening wants" is checkable. Overlap with a
  *higher-priority* sibling is allowed, because `findBid` sorts by priority and
  would never choose the catch-all for such a hand.
- **termination** — a leaf must be a finished auction (three passes after a
  bid). Anything else is reported as an unfinished position.

## Syntax

Line-oriented, indentation-structured. Comments are `#`.

### Declarations

```
system <id>              metadata: name, summary, max-depth
def <name> <constraint>  a named shorthand
ladder <name>(params)    a reusable partition of hand space
block <name>(params)     a reusable set of call rules
open                     the root: what we do as dealer
interference             what the opponents do, written once
wrong                    why-wrong text for calls the system never makes
```

### A call rule

The head is the call. What follows is the constraint, then inline attributes,
then attributes on indented lines. A trailing `@name` tags a convention.

```
2NT  hcp 13+, {M} 4+   priority 3   @jacoby2nt
  shows game force; four+ {M}
  denies a side singleton
  why   Jacoby 2NT is a game-forcing raise that keeps the auction low enough
        to investigate slam. Prose wraps freely on deeper lines.
  agree {M}
  forcing game-forcing
  then  jacoby-answers(M={M})
```

| attribute | meaning |
|---|---|
| `shows` / `denies` | `;`-separated bullet points → `promises` / `denies` |
| `why` | free prose, the teaching layer |
| `then` | the block for **our side's next turn** (two seats on) |
| `contested` | used instead of `then` when the opponents have come in |
| `use` | splice a ladder's branches in place |
| `if` | a guard on abstract auction state |
| `priority` | tiebreak when several rules fit one hand; may be a `{param}` |
| `alias` | override the display string (`2♣ Stayman`) |
| `agree` | the suit this call agrees as trump |
| `forcing` | `invitational` \| `forcing` \| `game-forcing` \| `signoff` |
| `asking` | names a convention awaiting an answer |
| `sets` | free-form flags later rules can test with `if flag <name>` |
| `instruction` | how to derive the call when it depends on the hand |
| `else` | assert this rule is exactly its siblings' complement |
| `wrong` | declare this call wrong *here*, with the reason |
| `cover` | (set level) assert the set is total |
| `domain` / `trump` | (set level) scope the set, and supply `sp`'s trump |

#### Call patterns

The head is usually a literal call — `2NT`, `3H`, `pass`, `X`, `XX` — or one
built from a parameter, `2{M}`.

`^S` is the **cheapest bid in that strain**: the lowest spade bid that outranks
the standing bid. Each extra caret steps one level higher, so `^^S` is the jump.

This exists because a raise of partner's suit does not have a fixed level. Over a
1♠ overcall a spade raise is 2♠; over 2♥ it is *still* 2♠, because spades outrank
hearts at the same level; over 2♠ a club raise is 3♣. The level depends on the
standing bid's **rank**, not just its level, so writing it out means either
getting it wrong somewhere or splitting one rule set into one per level. An
opening is always at the one level, which is why the response tables can write
`2{O}` literally and the advancer tables cannot.

A caret pattern that steps off the top of the ladder resolves to nothing and the
rule is skipped, like any other call the auction has already passed.

### Constraints

A disjunction of conjunctions. `,` is AND, `|` is OR, `|` binds loosest,
parentheses group.

```
hcp 13+              hcp 15-17            hcp <=10          hcp 15
H 5+                 S 4-5                short 2+          short <=1
sp 6-9               sp(H) 6-9            tp 13+            r20 20+
H>S                  H>=S                 balanced          any
note "two keycards"  py no_wasted_values
```

Every metric is one `graph/matcher.ts::handMatches` already evaluates — `hcp`,
`totalPoints`, `supportPoints`, `ruleOf20`, `length`, `shortness`, `longer`,
`anyOf`, `notes` — so a parsed constraint exports to `when` verbatim. Nothing is
invented at emission time, and factors shared by every branch of a disjunction
are hoisted out of the `anyOf` so the result stays readable.

`sp` takes its trump from the enclosing `trump`, which is what lets one raise
ladder serve hearts and spades.

### Guards

`if` conditions test the *abstract auction state*, never the literal path —
which is what lets one rule serve every auction that arrives at the same
situation:

```
contested  uncontested  fit  fit H  forcing  asking  asking stayman
flag <name>  level <=3  depth >=8  role responder  A == B  !<any of these>
```

### Compression

A raise structure is one ladder, instantiated wherever it applies. Parameters
substitute into call patterns, constraints and prose alike — in three forms,
because a suit has to read as a letter in a rule and as a word in a sentence:

| form | with `M=H` | use |
|---|---|---|
| `{M}` | `H` | constraints, call patterns, `agree`, arguments |
| `{M:name}` | `hearts` | `shows`, `denies`, `why` |
| `{M:sym}` | `♥` | `alias` |


```
ladder major-raise(M, step)
  domain {M} 3+
  trump  {M}
  4{M}       sp 14+, {M} 3+    shows three+ {M}; 14+ support points
  3{M}       sp 10-13, {M} 3+  shows limit raise
  {step}{M}  sp 6-9, {M} 3+    shows simple raise
```

The opponents are written once in `interference` and consulted at every opponent
seat. The compiler inserts the `(pass)` layer itself — the 4,332 rows nobody
should ever have typed.

## Output

`bidc build` writes to `out/`:

| file | what it is |
|---|---|
| `graph.json` | the DAG: one entry per *distinct* node, children by id. Anything derivable is left out — an empty rule, an empty promise list, a display string that is just the call. |
| `bids.json` | the same graph expanded to one row per path, in the `NodeRow` shape `graph/schema.ts` already defines. Drops into the app with no code change. |
| `wrong.json` | the why-wrong **rules**: patterns matched against a call in order, first hit wins. Eight rules, evaluated on demand, instead of a leaf node per legal call per position. |
| `bids.db` | a SQLite mirror of `bids.json`: one `bids` table keyed by path. Built here so the whole pipeline is one command. |
| `conventions.json` | every `@convention` id the graph uses. |

Current SAYC build:

Written to `out/<system-id>/`:

```
1,748 distinct nodes    909 system · 839 opponent
  286 shared subtrees
graph.json  263 KB   bids.json  502 KB (2,863 rows)   bids.db  660 KB   wrong.json  2 KB
```

For scale: the corpus this replaces was 9,865 rows and 1.8 MB, of which 4,332
rows were content-free pass layers.

### Integrating with the site

The website (madschade.com, a separate repo) reads
`src/components/bridge/data/bids.json`, and that file is written by `bidc`,
never by hand. With `bidc` installed, after any `.bid` edit run this from the
website repo:

```sh
just bridge-export   # = bidc export --system sayc --to src/components/bridge/data --yes
```

`export` refuses to write anything if the system does not compile, so the site's
data is never half-updated. It also writes `graph.json` and `bids.db` alongside;
the app does not read either yet.

A call not in the graph is simply not part of the system. Nothing explains it;
that was a feature I added and removed, because mixing the system with its
complement made 95% of the graph "don't".

## The soundness invariant

**Every rule must mean the same thing at compile time and at run time.**

The constraint vocabulary is exactly what `graph/matcher.ts::handMatches`
evaluates — `hcp`, `totalPoints`, `supportPoints`, `ruleOf20`, `length`,
`shortness`, `longer`, `anyOf`, `notes` — and that is a hard ceiling, not a
starting point. Anything that narrowed the compile-time hand set but could not be
expressed in `when` would let the compiler prove coverage over a rule that ships
as something much wider. A proof about a different rule than the one that runs is
worse than no proof.

An earlier version of this had a Python predicate hook. It was removed for
exactly that reason: a predicate narrows the mask here, cannot cross into
TypeScript, and so exported as a `note` — which `handMatches` ignores. The rule
would have matched every hand at run time. `tests/test_emit.py` now asserts over
the whole compiled corpus that no `when` carries a key the matcher cannot read.

### Modelling limits

A `Hand` is HCP plus four suit lengths. It carries no honour placement, so some
real rules cannot be *checked* by either side:

- **"two of the top three honours", "an outside ace", "three kings".** These go
  in `note "..."`, which contributes nothing to the mask *and* which
  `handMatches` ignores. Transparent on both sides, so the invariant holds: it is
  documentation, and it is honest about being documentation.
- **"at most one doubleton".** `balanced` is approximated as
  `short 2+, C<=5, D<=5, H<=5, S<=5`, which admits 5-4-2-2.

Widening what can be checked therefore means widening `HandConstraint` and
`handMatches` **together** — add a `doubletons` range to the type and three lines
to the matcher, then the compiler can use it. That is the only sound way to grow
the vocabulary.

## Layout

```
bid/
├── README.md
├── Justfile               install / check / build / test (`just bid <recipe>` from the repo root)              this file
├── pyproject.toml
├── src/bidc/
│   ├── hands.py           the 21,280-class universe; bitsets
│   ├── constraints.py     symbolic for export, bitsets for proof
│   ├── calls.py           calls, auctions, the laws of bridge
│   ├── state.py           abstract auction state; the sharing key
│   ├── lines.py           indentation reader, source locations
│   ├── expr.py            the constraint mini-language
│   ├── decl.py            declarations and rules
│   ├── expand.py          forward closure, sharing, the proofs
│   ├── emit.py            graph.json / bids.json
│   └── cli.py             check / build / explain / stats
├── systems/
│   └── sayc/              ← the bidding system, as rules
│       ├── 00-system.bid      metadata and shorthands
│       ├── 10-openings.bid    the root, with `cover` and `else`
│       ├── 15-preempts.bid    weak twos and 3-level, one ladder each
│       ├── 20-responses-major.bid
│       ├── 30-responses-minor.bid
│       ├── 40-notrump.bid     Stayman, Jacoby transfers
│       ├── 50-strong-and-preempts.bid
│       ├── 80-competitive.bid the interference table
│       ├── 85-competitive-responses.bid
│       └── 90-wrong.bid       why-wrong text
├── editors/vscode/        syntax highlighting for .bid (symlink into ~/.vscode/extensions)
├── tests/
│   ├── test_compiler.py   the proof obligations fire when they should
│   └── test_emit.py       the artifacts are valid and agree with each other
└── out/<id>/              ← compiled artifacts (gitignored)
```

## What is not written yet

`bidc check` passes with no errors, which means every position the system *does*
describe has a proved answer: every `cover` is total, every `else` is exactly its
siblings' complement, and no node promises something its own seat has denied.

It does not mean the system is complete, and the distinction matters because the
incompleteness is a **warning, not an error** — an unwritten situation ships:

```
20086 distinct nodes (9064 system, 11022 opponent) · 4220 shared subtrees
warning: 11868 position(s) have no rule (30 distinct situations to write)
```

Every one of those 11,868 is recorded, not estimated. A leaf is either an auction
that really ended or a position in that list; the test
`test_every_leaf_is_either_a_finished_auction_or_a_recorded_gap` is exhaustive
over the graph and passes with zero unexplained. So nothing stops silently — but
nothing stops you shipping it either.

The queue, by whose turn it is and how many calls that seat has already made.
Gaps after a forcing call are ranked first regardless of count, because an
auction cannot legitimately end there:

| positions | situation |
|---|---|
| 5961 | responder, contested, turn 2 |
| 2439 | responder, contested, with a fit, turn 2 |
| 1116 | advancer, contested, turn 2 |
| 441 | opener, contested, turn 3 |
| 399 | responder, contested, with a fit, turn 3 |
| 391 | responder, contested, turn 3 |
| 287 | advancer, contested, with a fit, turn 2 |

Each layer written reveals the next, and the ratio is steep: writing the advancer
chapter (three situations, ~150 lines) took the graph from 7,082 nodes to 20,086
and *raised* the gap count, because 11,000 newly reachable positions arrived
behind it. That is the shape of the work, not a defect — but it means the gap
count is not a progress bar, and a falling count is not the goal.

### Known weaknesses in the report

- **It ranks by position count, not by severed subtree.** A hole at depth 2 cuts
  off far more than one at depth 10, but counts the same. Two bugs found by
  clicking around the site rather than by reading the report — no continuation
  after `1NT`, and none after `1H 1NT` — sat 16th and lower in it.
- **The situation signature is the work list.** `responder, contested, turn 2`
  tells you what `on` guard to write, which is the useful form, but one signature
  can hide several genuinely different situations.

### Modelling limits, structural rather than incremental

- **Nothing asks for slam.** Blackwood and the cuebidding machinery have no
  rules, so no auction reaches a 5-level ask. This is a missing chapter, not a
  limitation of the model.
- **A seat that has passed is limited by it.** The graph roots at the dealer, and
  `P` carries a real constraint (≤10, or 11-12 failing the Rule of 20). So from
  the dealer's chair you cannot face an opening holding 15. That hand exists in
  the graph at the seats that actually face an opening — `1H/1N` is the 15-18
  balanced overcall — so it is a question of which seat a consumer treats as the
  user, not a hole in the system.
