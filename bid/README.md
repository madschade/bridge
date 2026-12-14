# bidc — a compiler for bridge bidding systems

A bidding system is written as rules in `.bid` files under `systems/<id>/`.
`bidc` compiles them into the bidding graph, and **proves** the system is
complete while doing it. One directory per system, named by the system's id.
A system that plays another with changes `extends` it (see [Extending a
system](#extending-a-system)), so a new system writes only what it plays
differently.

## Install

```sh
just tools             # once: elan, which installs Lean (the version in lean-toolchain)
just install           # `bidc` on your PATH (a link to the build) + .bid highlighting in VS Code
just install cursor    # same, highlighting in cursor / insiders / vscodium instead
just install no        # `bidc` only, no editor extension
just uninstall         # takes the same editor argument
just editor-install    # just the highlighting, for another editor
```

From the repo root these are `just bid install`, and so on. The install is a
link to `.lake/build/bin/bidc` on purpose: `bidc` reads `systems/` and
`prelude/` from this checkout, so `.bid` edits take effect without
reinstalling, a `lake build` updates the installed `bidc`, and any consumer can
run `bidc export` from its own directory.

## Develop

`bidc` is written in Lean 4; `lake build` builds it and checks every proof in
it. The recipes run `.lake/build/bin/bidc`, building it first.

The compiler's tests are golden: `tests/golden/<suite>/<group>/<case>/` holds a
command line (`args`) and what `bidc` must print (`expected`), and
`tests/Run.lean` runs them (`lake test` for the `fast` suite, `lake exe bidtest
systems` or `big` for whole systems). `lake exe bidtest --bless <suite>`
rewrites a suite's expected outputs from what `bidc` prints now: review the
diff before committing it.

```sh
just check             # compile and report; non-zero exit on any error
just build             # compile and write out/
just explain 1H-P-1S
just stats
just test              # golden tests (tests/golden/fast), small fixture systems
just test-systems      # golden tests on whole systems (tests/golden/systems)
just conform           # check every system against its specification
                       # `just lint` / `just fmt` live in the repo-root Justfile
```

## The model

Each *rule* is written once, and the compiler produces the per-auction rows:
shared structures are not copied under every occurrence, the opponents' calls
need no hand-written layer, and a contradiction four levels deep is a compile
error rather than something an audit has to find.


At any position, the laws of bridge permit a fixed set of calls — after `1H`
`Pass`, exactly 33. The compiler walks forward from the deal, asks
`legal_calls()` what is permitted, and asks the rules what each one *means*.
Nothing is enumerated by hand, so which positions exist is a property of the
algorithm rather than a claim about how carefully someone typed.

**The graph holds only the calls the system makes.** Of those 33 legal calls,
SAYC produces 11. The other 22 are not nodes: a call no hand produces is not part
of the system, and putting it in the graph would mix the system up with its
complement.

**One valid call per hand, not per position.** A position branches because the
*hand* varies, not because the system is undecided. The 11 calls SAYC produces
after `1H` `Pass` partition hand space between them, and two obligations make
that exact:

- `cover` — every hand that can be dealt here matches **at least one** call
- disjointness — at equal priority, **at most one** call matches any hand

Together: exactly one. So a rule may be written broadly and leave its
carve-outs to `priority`: 1D can say `hcp 13-21` and let the higher-priority 1NT
take the balanced 15-17s. What a call **shows** — what its seat is known to
hold from then on, which every later position reads — is its rule less the
hands a higher-priority sibling takes, so the rebids after 1D never have to
cover a 15-17 balanced hand. Both obligations are proved by exhaustive
evaluation over **93,692 hand classes** — every (shape, HCP, aces, kings) some
real hand has, across the 560 shapes — as bitsets. A position whose rules say
which suit an honour is in (`top`, `ak`, `side-ak`) is proved over a refined
universe instead, where each class is split by which of the ace, king and queen
each suit holds: 2,116,496 classes, built only when such a position is reached.
What a call there shows is projected back onto the coarse classes for the
positions after it, which can only make them consider more hands, never fewer. No solver, no sampling, and a failure prints witness
hands:

```
systems/sayc-booklet/10-standard-openings.bid:15: error: `cover` fails in root '__root__': 112 of 94236
reachable hand classes match no call here
     at: (root)
   hint: uncovered examples: 5-4-2-2 15hcp 1A 1K, 5-4-2-2 15hcp 1A 2K, 5-4-2-2 16hcp 2A 0K
         add a branch for them, or widen a range
```

The other obligations:

- **satisfiable** — a rule's constraint must admit a hand, or it is an error. A
  hand does not change during an auction, so where a rule contradicts what its
  seat has already shown, it does not apply at that position; `cover` then
  reports any hands the skip leaves without a call.
- **`else`** — a rule marked `else` must be *exactly* what its siblings leave
  over. This is the obligation that carries weight where `cover` goes vacuous:
  `pass` claims every hand, so totality there proves nothing, but "pass is
  precisely the hands no opening wants" is checkable. Overlap with a
  *higher-priority* sibling is allowed, because a consumer picks the
  highest-priority match (see [Output](#output)) and would never choose the
  catch-all for such a hand.
- **chosen** — a rule every hand of which goes to a higher-priority sibling is
  never made. It gets no node there, and a rule for which that is true
  everywhere it applies is a warning.
- **termination** — a leaf must be a finished auction (three passes after a
  bid). Anything else is reported as a gap: a position no situation describes.
  Gaps are a **warning, not an error**, so a green `bidc check` proves every
  position the system *does* describe, not that the system is complete. The
  report groups gaps by the situation an `on` guard would have to name, with
  gaps after a forcing call first.

## Syntax

Line-oriented, indentation-structured. Comments are `#`.

### Declarations

```
system <id>              metadata: name, summary, max-depth, extends
import <module>, ...     read conventions/<module>.bid into this system (no system uses it now)
replace <declaration>    override an imported def, const, ladder, block, `on` or `open`
remove on <guard>        drop an imported `on`
extend on <guard>        add rules, `cover`, `fallback` or `partial` to an imported `on`
def <name> <constraint>  a named shorthand
const <name> <number>    a named number, written {name} in a rule
ladder <name>(params)    a reusable partition of hand space
block <name>(params)     a reusable set of call rules
open                     the root: what we do as dealer
on <guard>               the rules for every position in a situation
```

### Situations

Nothing names what happens after a call. An `on` rule set declares the
*situation* it describes, and at every position the compiler applies the one
whose guard matches the auction state:

```
on responder, partner-opened 1-major as M, other-major as X, our-first-turn, uncontested
```

A clause may bind a variable (`as M`) that the rules then interpolate, so one
rule set serves 1♥ and 1♠ alike. More clauses means more specific, and the most
specific match wins; two equally specific matches are an error. Both
partnerships bid the same system, so the same situations apply at every seat
and roles are read relative to whoever is to call. `bidc check` lists the full
condition vocabulary when it meets an unknown one. `not` negates any condition
that binds nothing (`not partner-passed`); it counts as one clause.

A `fallback` situation is a general principle: it applies only where no other
situation matches. A `partial` situation speaks for some hands and leaves the
rest to the fallback that matches the same position, if one does:

```
on responder, our-calls 1, partner-opened 1NT, flag stayman
  partial
  3C  C 5+, hcp 14+   priority 2
  pass  priority -1   else
```

Its own calls rank first, then the fallback's, then one catch-all: its bare
`else`, or the fallback's. A call it has is its own, and the fallback's rule for
that call is left out. With no fallback there, it stands alone.

A condition about a bid (`partner-opened`, `we-opened`, `they-opened`,
`partner-bid`, `we-bid`) names it by kind — `1-major`, `1-minor`, `1-suit`,
`1NT` to `4NT`, `2C`, `major`, `minor`, `suit`, `notrump`, `any` — or by the tag
of the rule that made it:

```
on responder, partner-opened @weak-two as T, our-first-turn, uncontested
```

The kinds say only what the call is. What a call means belongs to the system,
so a guard that depends on it names the tag: a system whose 2♥ is strong tags it
differently, and the weak-two situations do not apply to it. A tag no rule in
the system carries is an error. Written inline at the end of a call line, a tag
is that rule's own, so an `if` naming a tag goes on a line of its own.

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
```

| attribute | meaning |
|---|---|
| `shows` / `denies` | `;`-separated bullet points → `promises` / `denies` |
| `why` | free prose, the teaching layer |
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
| `cover` | (set level) assert the set is total |
| `fallback` | (set level, `on` only) a general principle: applies only where no other situation matches |
| `partial` | (set level, `on` only) the set gives calls to some hands; the rest fall to the `fallback` situation of the same position |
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
doubletons <=1       aces 1               kings 0 | kings 4
top S 2+             ak H 1+              side-ak 0         note "text for people"
```

`top` counts the ace, king and queen of a suit, `ak` its ace and king (a
control, a feature), and `side-ak` the aces and kings outside the `trump` suit.
A `note` is text for people: it matches every hand and nothing evaluates it,
so a rule never rests on one.

Each metric maps to one `when` key (see [Output](#output)), so a parsed
constraint exports verbatim. Factors shared by every branch of a disjunction
are hoisted out of the `anyOf` so the result stays readable.

`sp` takes its trump from the enclosing `trump`, which is what lets one raise
ladder serve hearts and spades. It counts dummy points: HCP plus shortness
outside the trump suit, worth what the trumps can ruff — void 5, singleton 3,
doubleton 1 with four or more trumps; 3/2/1 with three; nothing with two or
fewer.

#### Partnership totals

```
team-hcp 25+         our HCP plus partner's shown minimum HCP
team-sp 25+          our support points plus partner's, in the `trump` suit
team-hcp-max 25+     …plus partner's maximum instead: could we have it?
team-sp-mid 25+      …plus the median of partner's range: would we, usually?
team S 9+            our spades plus partner's shown minimum spades
team-aces 4          our aces plus partner's: none missing
team-kings 3+        our kings plus partner's
```

Most bidding decisions are about the partnership, not one hand: is there a game,
how many trumps do we hold, how high can we compete. Written against one hand,
each such rule has to bake in what partner showed at one specific turn, so it
serves that turn only. Written as a total, one rule serves every position where
the question arises.

The compiler resolves them while it walks: at each position it reads partner's
HCP range, support-point range per suit, and shortest possible length per suit
off partner's accumulated promise, and rewrites the total as a plain bound on
this hand. `team-sp` reads partner in whichever unit partner actually limited —
a raise promised support points, a rebid HCP — since in the other unit either
looks unlimited. `-mid` is the median over partner's possible hands, so a few
outlying shapes do not move it. Opposite a 12+
opening, `team-hcp 25+` is `hcp 13+`. Only `hcp` and length bounds reach the
export, so the soundness invariant below holds unchanged. A total that partner
has already settled — no hand can make it, or every hand does — makes the rule
not apply, or no bound, at that position; neither is an error.

They need a position to read partner from, so they are not allowed in a `def`
or a set's `domain`. The totals they test for are named numbers instead, each
declared once with `const` and written `{name}` wherever a rule uses it:

```
const game 25

  4{M}  team-sp {game}+   priority 5
```

A `const` is filled in once the whole system is read, so a system that
extends another changes every rule using it with `replace const game 26`. A
`{name}` left in a situation that is neither a `const` nor a variable its guard
captures is an error.

`team-aces` and `team-kings` are counts, so partner's side is a set, not a range:
after "none or all four" partner holds 0 or 4, never 2. This hand qualifies only
if the total is in range whichever count partner can hold opposite it, and what
partner can hold is limited by the deck — four aces, four kings, and 12 HCP of
queens and jacks between the two hands. That is how an 18-count with no ace,
facing a 15-17 notrump that answered "none or all four", knows partner has all
four. A hand the deck cannot deal opposite partner's answer never occurs, so
it goes whichever way keeps the bound simplest: opposite "none or all four",
`team-aces 4` is just `aces 4`, and an HCP range appears only where the deck
decides it. The deck also limits what a seat can hold at all — 40 HCP, four
aces and four kings, less what the other seats have shown — so opposite a
Blackwood answer of one ace no hand holds four, and `cover` never asks about
one.

### Guards

A rule's `if` narrows the situation for one rule. Its clauses are the same
conditions an `on` guard uses, except those that bind a name (`as M`), and two
kinds of comparison, of words once bound and of suit rank:

```
uncontested, level <=2, not they-showed {V}
{V} != {O}
{V} > {O}      suit rank, C < D < H < S; also <, <=, >=
```

`not` negates a clause. An unknown condition is an error.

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

The opponents need no rules of their own: they bid the same system, so their
calls, passes included, come from the same situations.

### Files

A system is every `.bid` file under `systems/<id>/`, read together as one
program; only `00-system.bid` declares `system`. The numbers in the file names
order the chapters for a reader. A rule may use a `def`, a `block` or a `const`
from any file of the system, or of a system it extends.

`import <module>` reads `conventions/<module>.bid`, from the nearest
`conventions/` folder, into the system: a chapter shared by systems that do not
extend one another. No system uses it now; each chapter lives in the one
system that states it.

A name or a situation declared twice is an error. To play something differently
from a system it extends, `replace` it:

```
replace block major-1nt-response(M)
  1NT  hcp 6-12, {M} <=2   priority 1
    forcing forcing
```

`replace` takes `def`, `const`, `ladder`, `block`, `on <guard>` (the guard written as the
module writes it) and `open`, and stands in for the original wherever that is
used. What it replaces must exist, so a module that renames something cannot
leave a replacement silently overriding nothing. Where a system adds to a
situation rather than replacing it, a more specific `on` does that without
`replace`: more clauses win.

To add calls to a situation without restating it, `extend` it. The rules are
added beside the ones already there, and `cover`, `fallback` or `partial` may be added
too; a `domain` or `trump` is changed only by `replace`. What it extends must
exist, as with `replace`:

```
extend on anyone, partner-contract, partner-bid suit as P, they-doubled, level >=4, contested
  cover
  pass  priority -1   else
```

To take a situation out, `remove` it. The positions it described go to
whatever else matches them, as if it had never been declared. What it removes
must exist, and a situation is replaced or removed once:

```
remove on anyone, asking gerber-kings
```

### Extending a system

A system can be another system with changes. `extends` reads the other system
(`systems/<id>/` beside this one) first: its files, what it replaces and
extends. This system's own files are read on top:

```
system two-over-one
  name 2/1 Game Force
  extends sayc
```

The system takes everything the one it extends declares, `max-depth` included,
unless it says otherwise; its `replace`, `remove` and `extend` change what that
system declares, including what that system itself replaced. Systems can extend
in a chain (`two-over-one` extends `sayc`, which extends `sayc-booklet`); a
cycle is an error.

Conformance cases stay with the system (`systems/<id>/conformance/`): a case
checks an agreement of that system, wherever its rule is written.

## Output

`bidc build` writes to `out/<system-id>/`:

| file | what it is |
|---|---|
| `graph.json` | the DAG: one entry per *distinct* node, children by id. Anything derivable is left out — an empty rule, an empty promise list, a display string that is just the call. |
| `bids.json` | the same graph expanded to one row per path, one JSON object per line. |
| `bids.db` | a SQLite mirror of `bids.json`: one `bids` table keyed by path. |

`bidc stats` prints the size and shape of the current build.

### Rows

A row of `bids.json` has `path`, `call`, `when`, `display` and `promises`, and
optionally `denies`, `why`, `followUp`, `conventionId`, `instruction` and
`priority`. `path` is the auction as `/`-joined segments — `1C`, `3N`, `P`, `X`,
`XX` — and a row's parent is the row at its path minus the last segment.

### `when`

`when` is the hand a call promises, using exactly these keys: `hcp`,
`totalPoints`, `supportPoints`, `ruleOf20`, `length`, `shortness`, `doubletons`,
`aces`, `kings`, `top`, `ak`, `sideAk`, `longer`, `anyOf`, `allOf`, `notes`. A
consumer evaluates it as follows:

- top-level keys are ANDed with each other, with the `anyOf`, and with every
  group in `allOf` (each itself a `when`, usually one `anyOf`)
- `notes` are documentation and never evaluated
- `{}` matches every hand

`when` is the rule fully expanded — `def`s replaced by what they mean, partnership
totals resolved for the position, overlapping bounds merged — and factored: the
bounds every case shares sit at the top level, and each independent choice is one
`anyOf`. 1D's two choices, strength and diamond length, export as

```
{"length": {"H": {"max": 4}, "S": {"max": 4}},
 "allOf": [{"anyOf": [{"hcp": {"min": 13, "max": 21}},
                      {"hcp": {"min": 11, "max": 12}, "ruleOf20": {"min": 20}}]},
           {"anyOf": [{"length": {"D": {"min": 4}}, "longer": [...]},
                      {"length": {"C": {"max": 2}, "D": {"min": 3, "max": 3}}}]}]}
```

rather than the four cases they multiply out to. A consumer can render it as text
as it stands; there is no second, display-only copy of the rule.
- among the calls at a position, the highest-priority match is chosen, at the
  user's own seat only

Every seat's calls carry a `when`, the opponents' included: it is the record of
what their call showed.

### Exporting

`bidc export --system <id> --to <dir>` writes one system's `bids.json`,
`bids.db` and `graph.json` into a directory a consumer owns. It refuses to write
a system that does not compile, so the consumer's data is never half-updated,
and asks before overwriting unless given `--yes`.

An export is skipped when it is already current. Beside the files it writes
`.bidc-fingerprint`, a hash of everything they were made from: every source
file the system reads (its own and those of the systems it extends), the compiler's
own code, and the options that shape the output. When the destination holds
the files and a matching fingerprint, `export` says so and compiles nothing;
`--rebuild` exports anyway. The fingerprint is removed before a new export is
written and written only after a clean one, so an interrupted export, or one
forced through errors with `--force`, is never taken for current.

`bidc export --all --to <dir>` writes every system, each into `<dir>/<id>/`,
and beside them `systems.json`: one `{"id", "name", "summary"}` per system, so a
consumer can list the systems without reading a graph. It is written only when
every system exported, so it never names a system whose export failed.
`--system` given more than once (`--system sayc --system two-over-one`) does
the same for just those systems.

`--web` writes the sharded format a website fetches instead of `bids.json`, `bids.db`
and `graph.json`: `meanings.json`, each distinct row once; `nodes/<k>.json`, the
tree in shards of 1,024 nodes (`--shard-size` sets another), each node
`[meaning, ...children]`; and
`index.json`, the roots, node count, shard size and a `version` hashed from the
content, for the pages to fetch the other files with `?v=<version>` so a browser
never mixes two exports. `Bid/Build/Web.lean` describes the layout.

### The TypeScript runtime

`python -m bidreader.runtime --out <dir>` (in `reader/`) writes `runtime.ts`,
the rules a website needs to bid by an export: a hand's facts and valuations,
whether it meets a `when`, the laws of the auction, the contract an auction
reaches, and the result of a contract. Beside it, `conformance.json` holds the
Python reader's answers on seeded hands, `when`s and auctions; `--check` checks
both runtimes against them (the TypeScript under `node`, 22.18 or later). It
is the reader's: nothing in it comes from the compiler.

### Bidding a hand

The `bidreader` package (`bid/reader/`) reads an export and bids dealt hands
from it, without the compiler: it reads only the export's files and
`bridgetypes`. `bidreader.db` reads `bids.db`:

```python
from bidreader.db import Bidder
from bridgetypes.calls import PASS
from bridgetypes.cards import Card

hand = [Card(c) for c in "SA SK SQ S3 S2 HA HK H2 D4 D3 D2 C3 C2".split()]
with Bidder("out/sayc") as sayc:  # the directory holding bids.db
    c = sayc.choose(hand, [PASS])
    c.call, c.why  # Bid(1, S), and the rule's reason
```

The hand is thirteen `Card`s, suit then rank (`SA`, `HT`, `C2`); the auction is
the `Call`s so far, from the dealer. `choose` takes the highest-priority call at the position
whose `when` the hand satisfies, the resolution described above. Leading passes
are dropped before the lookup, since the export starts every auction at its
first bid.

The export holds only auctions the system produces, so an auction outside it,
such as one where the opponents play another system, has no rule. `choose`
passes there and returns `found` false, with the `path` it looked up. The
bidder reads `bids.db` a position at a time and caches what it has read, so it
loads nothing up front.

## The soundness invariant

**Every rule must mean the same thing at compile time and at run time.**

The constraint vocabulary is exactly the set of [`when`](#when) keys, and that
is a hard ceiling, not a starting point. Anything that narrowed the compile-time
hand set but could not be expressed in `when` would let the compiler prove
coverage over a rule that ships as something much wider. A proof about a
different rule than the one that runs is worse than no proof.

That rules out arbitrary predicates on the hand: one would narrow the mask here
but could not be exported, so the rule would match every hand at run time. The
tests assert that no emitted `when` carries any other key.

### Modelling limits

A hand is HCP, four suit lengths, how many aces and kings it holds, and — where
a rule asks — which suits hold the ace, king and queen. It does not know the
jack's suit or the spot cards, so quick tricks and stoppers below the queen are
not checkable.

- **The tree starts at the opening.** Opening does not depend on how many
  players passed first, so a pass at the root is a leaf: the next seat is at
  the root again. The cost is that a passed hand's later calls do not change
  meaning — in real SAYC a passed responder's new suit is not forcing, here it
  means what it means for an unpassed one. A passed hand's *limit* is not lost
  to this: the rules are hand constraints, and a hand that could not open
  simply matches none of the 13+ ones.

Widening what can be checked therefore means adding a `when` key that consumers
evaluate **and** a metric here, together. That is the only sound way to grow the
vocabulary.

## Conformance

`bidc check` proves the system is complete: every auction it generates is
answered. It cannot see an agreement the system never makes, or a position a
general rule answers where the specification says something particular.
Conformance checks the system against its specification instead: each agreement
the source document states becomes a case, and `bidc conform` judges every case
against the compiled graph.

A system carries its cases beside its rules, in `systems/<id>/conformance/*.conf`,
so a new system brings its own specification and the runner is unchanged:

```
case negative double over a one-heart overcall
  ref     booklet: competitive bidding, negative doubles
  auction 1D 1H
  X shows S 4
  1S shows S 5+
  X forcing
```

| expectation | holds when |
|---|---|
| `<call> shows <constraint>` | every hand that makes the call satisfies it — the hands the seat can still hold that choose this call over every higher-priority sibling |
| `<call> present` / `absent` | the system does / does not make the call here |
| `hand S-H-D-C <hcp> -> <call>` | that hand class chooses that call |
| `<call> forcing` / `game-forcing` / `invitational` / `not-forcing` | the obligation the call leaves partner (an ask forces) |

`auction` lists the calls before the position (several `auction` lines may
follow one another in a case; each check uses the one above it); `trump` sets
the suit a `shows` constraint's `sp` reads; `ref` points at the source, in
paraphrase. `known <reason>` records a deliberate deviation: reported, not
failed — and when it starts passing the run fails until the mark is removed.

A system built on another includes that system's cases rather than copying
them, leaving out by title the agreements it plays differently. A title that
names no case is an error, so a renamed case cannot slip back in:

```
include sayc
  except strong jump shifts
```
A case also fails where the compiler reports an error on the way to a position
it checks, or at it. Each case compiles only the path it needs, so a suite runs
in seconds.

## Layout

```
bid/
├── README.md              this file
├── ARCHITECTURE.md        how the compiler is built: the pipeline, the modules, the words the code uses
├── DESIGN.md              the decisions behind it
├── Justfile               install / check / build / test (`just bid <recipe>` from the repo root)
├── lakefile.toml          the Lean package: `bidc`, and `bidtest` for the tests
├── Main.lean, Bid/        the compiler (ARCHITECTURE.md)
├── prelude/               the call classes and conditions every system is read on top of
├── tests/                 golden tests and the `mini` fixture system
├── reader/                `bidreader`, reading an export to bid a hand (a member of the repo-root uv workspace)
├── systems/               ← the bidding systems, one folder each
│   ├── sayc-booklet/
│   │   ├── 00-system.bid              SAYC as the booklet states it: its chapters and shorthands
│   │   ├── 01-point-counts.bid        game and slam totals, `const`s: common figures, not the booklet's
│   │   ├── 02-tuning.bid              judgment values the booklet leaves open, `const`s: ours, by name
│   │   ├── 10-standard-openings.bid   the openings, with `cover` and `else`
│   │   ├── 11-preempts.bid            weak twos and 3- and 4-level preempts, one ladder each
│   │   ├── 20-major-responses.bid     and Jacoby 2NT's continuations
│   │   ├── 21-minor-responses.bid
│   │   ├── 30-notrump.bid             Stayman, Jacoby transfers, and their continuations
│   │   ├── 40-strong-2c.bid           the strong artificial 2C, to the end of its auction
│   │   ├── 41-weak-two-responses.bid  facing a weak two
│   │   ├── 42-preempt-responses.bid   facing a three-level preempt
│   │   ├── 50-opener-rebid.bid
│   │   ├── 51-responder-rebid.bid
│   │   ├── 60-overcalls.bid           coming in over their opening
│   │   ├── 61-advancing.bid           partner overcalled or doubled
│   │   ├── 62-competing-over-our-opening.bid  when the opponents come in over ours
│   │   ├── 63-sos-redoubles.bid       SOS, and the redouble to play
│   │   ├── 70-slam.bid                Blackwood, Gerber, the Grand Slam Force (by `aces` / `kings`)
│   │   └── conformance/               the booklet's agreements, as cases (see Conformance)
│   ├── sayc/
│   │   ├── 00-system.bid              Standard American Yellow Card: extends sayc-booklet
│   │   ├── 10-booklet-departures.bid  where it plays differently from the booklet
│   │   ├── 20-where-the-booklet-is-silent.bid  what it adds where the booklet says nothing
│   │   ├── 30-placing-the-contract.bid  game, invite or stop, at any seat (a `fallback`)
│   │   ├── 31-competing-no-fit.bid    competing once neither side has a fit
│   │   ├── 32-doubled-contracts.bid   stand or run when our contract is doubled
│   │   └── conformance/               the booklet's agreements, as cases (see Conformance)
│   ├── goren/
│   └── two-over-one/
│       ├── 00-system.bid              2/1 Game Force: extends sayc…
│       ├── 10-two-over-one.bid        …and what it replaces
│       └── conformance/               what 2/1 plays differently, and SAYC's cases included
├── editors/vscode/        syntax highlighting for .bid (symlink into ~/.vscode/extensions)
└── out/<id>/              ← compiled artifacts (gitignored)
```
