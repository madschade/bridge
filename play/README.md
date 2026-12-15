# playc — card-play strategies for bridge bots

A card-play strategy is written as rules in `.play` files under
`strategies/<id>/`. Every decision a bot makes is in its file: which cards it
considers, when, how it judges between them, and how far ahead it imagines the
play. The language supplies facts about the cards, never decisions.

What a partnership has agreed (what a lead shows, what a signal asks for) is
written once in `conventions/`, and a strategy plays whichever convention its
partnership chooses. A strategy decides when to give a signal and what to do
with partner's; a convention says which card does it.

`playc` compiles each strategy to a JSON description that any runtime can
execute and to a TypeScript module that runs it as code, proves the strategy
can never be left without a card, and writes conformance cases that hold every
runtime to the same behaviour. This package also holds the Python runtime, the
TypeScript runtime the modules are written against, and the table that plays
the cards.

A bot is a strategy in a seat.

## Install

```sh
just install           # `playc` on your PATH (uv tool, editable) + .play highlighting in VS Code
just install cursor    # same, highlighting in cursor / insiders / vscodium instead
just install no        # `playc` only, no editor extension
just uninstall         # takes the same editor argument
just editor-install    # just the highlighting, for another editor
```

From the repo root these are `just play install`, and so on; `just install`
there installs this and `bidc` together. The install is editable, so `playc`
reads `strategies/` and `conventions/` from this checkout and `.play` edits
take effect without reinstalling.

## Develop

```sh
just check                  # compile every strategy and report
just build                  # write out/<id>/ (JSON, conformance) and out/ts/ (TypeScript);
                            #   skipped when the strategies, conventions and compiler
                            #   are unchanged (--rebuild)
just conform                # check both runtimes against out/
just play basic random 20   # 20 random deals: basic as North-South, random as East-West
just test
```

From the repo root these are `just play check`, and so on.
`playc play basic random --show` prints every card with the rule that chose
it, its `why`, and, for a rule that judges, the number each candidate got.

## Boards

`deal_board(seed)` (`dealBoard` in TypeScript) is the dealer and hands a seed
names on the website: bridgle's practice links deal it in the browser, and its
tables on their server. `playc build` writes `out/boards.json` from the Python
runtime, and `playc conform` holds both runtimes to it.

## The model

```
deal ──► Table ──view──► strategy ──card──► Table
```

- The **`Table`** holds the true deal and enforces the laws: following suit,
  who wins a trick, who leads next, declarer playing dummy's cards. Its state
  is a log of the deal, the contract and the cards played, and replaying the
  log rebuilds the table.
- A **view** is what one player knows at their turn. The table builds it for
  the player whose turn it is, and a strategy sees nothing else.
- A **strategy** walks its rules and plays a card.

### Visibility

A strategy declares what it sees, and the table hands over exactly that:

| visibility | the view holds |
|---|---|
| `seat` (the default) | the player's own cards, dummy's once the opening lead is made, every card played |
| `all` | all four hands |

`seat` is what a person at the table sees, and what strategies are written
for. `all` sees what no player can, and is there to compare against.

Every fact is computed from the view, so a `seat` strategy has no way to name a
card it cannot see.

### Seats

A seat is anything that chooses a card from a view: a bot, a person, another
process.

```python
class Seat(Protocol):
    visibility: Visibility

    def choose(self, view: View) -> str: ...
```

`play_out(table, seats)` asks the seat whose turn it is until all 13 tricks are
played. Dummy's cards are chosen by declarer's seat. A host that waits on people
drives the table itself instead: `table.player` says who is to choose,
`table.view(player, visibility)` is what to show them, and `table.apply(card)`
records the card.

Views, logs and contracts are plain JSON (`to_json`, `to_log`), so a seat can
run in a different process or language from the table.

## Syntax

Line-oriented and indentation-structured, like `.bid`. Comments are `#`.

```
strategy basic
  name Basic
  summary Textbook play.
  visibility seat

def contest   not partner-winning, any legal winning

on second-hand
  play lowest legal in led winning when contest, any led-card honours
    why Cover an honour with an honour.
  play lowest legal else
    why Second hand low.
```

### The header

| attribute | value |
|---|---|
| `name`, `summary` | prose |
| `extends <id>` | inherit another strategy |
| `visibility` | `seat` (the default) or `all` |

### Situations

`on` names the turns its rules apply to. Clauses combine with commas.

| clause | applies when |
|---|---|
| `any` | always |
| `declarer`, `defender` | the player's side |
| `leading`, `second-hand`, `third-hand`, `fourth-hand` | the position in the trick |
| `trumps`, `notrump` | the contract |
| `opening-lead` | a defender leading to the first trick |

At a turn, every situation that applies is consulted, most specific first: the
one constraining the most of role, position, contract and opening lead.

### Rules

```
play <cards> [maximizing|minimizing <number>] [when <test>] [chance <n>%] [else]
  why <prose>
  looking ahead with <strategy>              # or: looking <n> tricks ahead with <strategy>
  imagining <n> deals
```

Within a situation the rules are tried in order. A rule applies when its
`when` holds and its `chance` comes up (`chance 60%`: followed 60% of the
times it applies). It yields the legal cards among those it names, and the
first rule that yields a card decides:

- With `maximizing` or `minimizing`, each candidate is judged by the number,
  and the best is played. `it` in the number is the candidate.
- Otherwise any of the candidates is played.

Equal candidates are chosen between at random.

`else` marks a rule that always yields a card, and the compiler checks that it
does: it has no `when` or `chance`, and plays from `legal` or `hand`, or the
highest or lowest of either.

### Looking ahead

`looking ahead with <strategy>` judges each candidate by playing it on an
imagined table, letting every seat play on with `<strategy>`, and reading the
number at the end of the hand, from the judging player's side.
`looking <n> tricks ahead` stops instead at the end of the current trick and
`n` more. A strategy chosen inside a look-ahead looks no further than it does.

A `seat` strategy cannot play on without the hands it cannot see, so it adds
`imagining <n> deals`: each candidate is played on `n` deals of the unseen
cards, each consistent with the play so far (no seat holds a suit it has shown
out of), and judged by the average.

A look-ahead that names its own strategy is minimax: every seat plays the card
best for its own side, assuming the others do the same.

```
strategy rollout
  visibility seat

on any
  play legal maximizing tricks-for-us else
    looking ahead with basic
    imagining 8 deals
```

### Expressions

**Cards.** A set of cards, from one of these:

| set | cards |
|---|---|
| `legal` | the cards that may be played now |
| `hand` | the cards of the seat to play |
| `dummy` | dummy's cards, once the view shows them |
| `ours` | the cards of the player's side the view shows |
| `theirs` | the cards of the opponents the view shows |
| `played` | every card played so far |
| `unseen` | cards not played and in no hand the view shows |
| `trick` | the cards in the current trick |
| `winner` | the card winning the current trick so far |
| `led-card` | the first card of the current trick |
| `possible <seat>` | the cards `<seat>` may hold: its hand if shown, otherwise the unseen cards of suits it has not shown out of |
| `played-by <seat>` | the cards `<seat>` has played |
| `led-by <seat>` | the cards `<seat>` has played first to a trick |
| `discarded-by <seat>` | the cards `<seat>` has played to a trick of another suit, other than trumps |
| `it` | the candidate being judged, after `maximizing` or `minimizing` |

narrowed by any number of filters, in order:

| filter | keeps |
|---|---|
| `in <suit>`, `not-in <suit>` | cards of, or not of, the suit |
| `above <cards>`, `below <cards>` | cards higher, or lower, than every card of their own suit in `<cards>` |
| `except <cards>` | cards not in `<cards>` |
| `honours` | tens and higher |
| `masters` | cards that are the highest of their suit still unplayed |
| `winning` | cards that would win the trick so far; none when leading |
| `heading <n>` | cards at the top of a run of `n` consecutive ranks in the set |

and picked from with `highest`, `lowest`, `earliest`, `latest`, or an ordinal:
`4th highest`, `2nd latest`.
A filter's argument is one set or a parenthesised expression:
`hand above (possible lho in led)`. `highest` and `lowest` rank by rank, then
suit. `earliest` and `latest` go by the order the cards were played, and pick
only cards that have been: `earliest led-by partner` is partner's first lead.

**Suits.** `led`, `trumps`, `longest`, `shortest` (in `hand`; equal lengths go
to the higher suit), `longest-side`, `shortest-side` (not trumps), `spades`,
`hearts`, `diamonds`, `clubs`, and `suit-of <cards>`. `led` before a lead, and
`trumps` in notrump, name no suit, and `in` them keeps nothing.

**Numbers.** Whole numbers, `count <cards>`, `rank <cards>` (of the highest
card, 2 to 14; 0 for none), `tricks-for-us`, `tricks-for-them`,
`tricks-needed` (by the player's side to make or defeat the contract),
`tricks-left`, `trick` (the current trick's number), with `+`, `-`, `*` and
parentheses.

**Tests.** `partner-winning`, `opponents-winning`, `any <cards>`,
`no <cards>`, comparisons of numbers (`=`, `!=`, `<`, `<=`, `>`, `>=`), and
`not <test>`. Commas join tests that must all hold.

**Seats** are named from the player choosing: `me`, `partner`, `lho`, `rho`,
`declarer`, `dummy`. When declarer plays from dummy, `me` is declarer and
`hand` is dummy's cards.

`def <name> <expression>` names a set, a number or a test. A body is read as a
test if it can be, then a number, then cards.

### Agreements and conventions

Some things partners settle between them: which card a lead shows, which spot
cards ask for a suit. Each is an **agreement**, and a **convention** is one way
of settling it. They live in `conventions/`, a folder per agreement:

```
conventions/signals/00-agreement.play   the agreement: its terms
conventions/signals/standard.play       a convention: a seven or higher asks
conventions/signals/upside-down.play    a convention: a five or lower asks
```

An agreement names its **terms**, the words a strategy may use, each a set of
cards, a number or a test, and the convention a partnership plays when it
chooses none:

```
agreement signals
  name Signals
  default standard

# Following to partner's lead: the card that asks partner to go on.
term encouraging-card   cards
```

A convention defines every term, from its own `def`s alone, so it means the
same in every strategy. It may keep other `def`s to build its terms from;
strategies see only the terms.

```
convention standard
  name Standard signals

def encouraging-card   highest legal in led below (hand honours)
```

A strategy says which agreements it `plays`, and uses their terms without
defining them:

```
strategy basic
  name Basic

plays leads, signals

on defender, third-hand
  play encouraging-card when not contest, any hand in led honours, can-encourage
    why Partner's lead is not ours to win, and we hold an honour in it: ask
        partner to go on.
```

The strategy decides when to signal and what to do with partner's signals; the
convention decides which card that is. Which convention a strategy plays is
chosen when it is compiled, each agreement's default unless one is named:
`playc play basic --ew-agree signals=upside-down` sets basic against itself,
East-West signalling upside down.

### `extends`

A strategy that extends another inherits its header, the agreements it plays,
its `def`s and its situations. It may play more agreements. Its own header
attributes and `def`s replace the parent's, and a replaced `def` means the new
thing in the rules it inherits too. An `on` naming the same situation replaces
the parent's rules there.

## What the compiler proves

Every turn has a role, a position in the trick, a contract type, and is or is
not the opening lead: 18 possible combinations. Each is checked.

- **covered** — at every turn, the situations that apply reach a rule that
  always yields a card. A strategy is never left without a card.
- **unambiguous** — two situations applying to the same turn are not equally
  specific.
- **reachable** — no rule follows one that always yields a card; a situation
  never consulted is a warning.
- **honest about the future** — a `seat` strategy looks ahead only on deals it
  imagines.
- **closed** — every strategy a look-ahead names exists and compiles.

## What it does not do yet

- **Bidding in imagined deals.** `imagining` deals the unseen cards knowing
  only the play; the auction does not narrow the hidden hands.
- **Signals in imagined deals.** What partner's signals show about where the
  honours lie is ignored there too.
- **Declarer facts.** Rules can say little about declarer play: entries, the
  opponents' trumps still out, the losers in a suit.
- **Conventions.** Fourth-best leads, and attitude signals, standard or
  upside-down: no count or suit-preference signals. A strategy's conventions
  are fixed when it is compiled, not chosen at the seat.
- **Scoring.** `playc play` reports tricks, not the score.
- **Speed.** `double-dummy` takes about two seconds a deal.

## Output

`playc build` writes `out/<id>/`:

| file | what it is |
|---|---|
| `strategy.json` | the compiled strategy, its conventions and `extends` resolved and `def`s expanded |
| `conformance.json` | fixed turns, and what the strategy must do at each |

and `out/ts/`, the strategies compiled to TypeScript:

| file | what it is |
|---|---|
| `<id>.ts` | one strategy as code: `choose(view, rng)` walks its situations and rules as `if`s, each expression written out as calls on the runtime, each look-ahead a direct call of the strategy it names |
| `runtime.ts` | what the modules are written in: cards, SplitMix64, the table, the facts, choosing and looking ahead. Copied from `src/playc/runtime/ts/`, where it is maintained as the twin of the Python runtime (`runtime/bot.py`) |
| `index.ts` | `strategies`, every module by id |

The modules import each other and the runtime with `.ts` extensions and use
no TypeScript-only syntax, so Node 22.18+ runs them as they are, and a bundler
compiles them with `allowImportingTsExtensions`. They avoid BigInt literals, so
any target from ES2017 up compiles them. A consumer copies `out/ts/` whole and
never edits it.

```ts
import { Rng, Table, Contract, randomDeal } from './runtime.ts'
import { strategies } from './index.ts'

const basic = strategies.basic
const table = new Table(randomDeal(new Rng(1)), new Contract(4, 'S', 'S'))
const d = basic.choose(table.view(table.player, basic.visibility), new Rng(2))
d.card, d.why  // the card, and the rule's reason
```

`playc conform` runs the conformance cases against both runtimes, the
TypeScript under `node` (`--runtime py|ts|all`), and the test suite plays whole
hands in both and requires them to agree card for card.

### `strategy.json`

`id`, `name`, `summary`, `visibility`, and `situations` in the order a runtime
consults them, each with `on` (the attribute values it requires: `role`,
`position` 1-4, `denom` `trumps`/`notrump`, `opening`) and `rules`.
`library` holds every other strategy a look-ahead reaches, by id, each with
its `visibility` and `situations`.
`agreements` holds the convention it plays for each agreement, when it plays
any; their terms are already expanded in the rules.

A rule has `play` (cards), and optionally `maximizing` or `minimizing` (a
number), `when` (a test), `chance` (a percentage), `lookAhead`
(`{"with", "tricks"}`, `tricks` null for the end of the hand), `deals`, and
`why`. Every situation and rule has `at`, its source location.

Expressions are JSON objects:

| kind | forms |
|---|---|
| cards | `{"set"}` (with `"seat"` for `possible`, `played-by`, `led-by`, `discarded-by`), `{"pick", "n", "of"}`, `{"in" or "not-in": suit, "of"}`, `{"above", "below" or "except": cards, "of"}`, `{"filter", "of"}`, `{"heading": n, "of"}` |
| suit | `{"suit"}`, `{"suit-of": cards}` |
| number | `{"num"}`, `{"count": cards}`, `{"rank": cards}`, `{"number"}`, `{"op", "args"}` |
| test | `{"and": [...]}`, `{"not"}`, `{"any": cards}`, `{"no": cards}`, `{"test"}`, `{"cmp", "args"}` |

### Conformance

A case is a view, a seed, and what the strategy does with a generator seeded
from it: the rule that decides (`at`), the `candidates` it names, the `values`
it gives them when it judges, and the `card` played. `playc conform` checks
this runtime against `out/`.

The generator is SplitMix64 (`bridgetypes.rng`), and the runtime draws from it in a
fixed order: once for each `chance` that is tested; while imagining deals,
to shuffle and deal the unseen cards; and once to choose among the
candidates, which are kept from clubs to spades, two to ace.

### Cards and seats

A card is suit then rank: `SA`, `HT`, `C2`. Seats are `N E S W`. A contract is
`{"level", "denom", "declarer", "doubled"}`, with `denom` one of `C D H S N`.
