# TODO

## ⚠️ KNOWN MISSTATEMENTS OF SAYC — FIX BEFORE WRITING NEW CHAPTERS ⚠️

These are places where the system **says something SAYC does not**. A gap is
honest; these are not. Each one also skews every rule built on top of it,
including the `team-` totals the general chapters rely on.

Checked against the ACBL Standard Yellow Card booklet (rev. April 2003 —
read it online: https://www.bridgehands.com/Conventions/SAYC_System_Notes.pdf).

**Still differs from the booklet:** the booklet's agreements are checked by
`bidc conform` against `bid/systems/sayc/conformance/` (91 cases). Deliberate
deviations are recorded there as `known` cases, with the reason, and the run
fails if one starts passing; today there are none. Add a case before changing
an agreement.

Not SAYC, so deliberately absent: doubles of their artificial bids, lead-directing
or takeout (Stayman, transfers, a 2♦ waiting bid). The defender passes there. The
one exception is a strong 2♣: a double of it is lead-directing (five+ clubs,
8+ HCP), because the booklet says how the 2♣ side answers a double, and a
conformance case holds it to that.

Accepted simplifications, stated in the source and the README rather than
hidden: third/fourth-seat openings use first-seat rules; a passed hand's calls
keep their unpassed meanings.

## How to read the gap report

`bidc check` prints two warnings, and both are work to do:

- **"position(s) have no rule"** — nothing describes the position.
- **"position(s) leave some hands without a call"** — a rule set without
  `cover` applies but does not answer every hand.

Both are at zero for SAYC and 2/1 (2026-10-07): every auction either system
generates ends, within the 40-call safety limit, with 0 errors and 0 warnings.

## bid — the language and compiler

- **The gap report ranks by position count, not by severed subtree.** A hole at
  depth 2 cuts off far more than one at depth 10 but counts the same.
- **One gap signature can hide several situations.** `responder, contested,
  turn 2` says which `on` guard to write, but may cover genuinely different
  auctions.

## bid — the SAYC system

Every position has a rule, and every agreement the booklet states is checked
(`bidc conform`, 91 cases). What remains is not a known misstatement:

- **Third and fourth seat** open on first-seat rules, and **a passed hand's
  calls** keep their unpassed meanings. The booklet leaves both to judgement
  ("normally", "may open lighter"); stated in the source and the README.

## bid — the 2/1 system

`systems/two-over-one` is SAYC's chapters with a game-forcing two-over-one, a
semi-forcing 1NT response to a major, weak jump shifts, fast arrival in the
game force, and three-card limit raises through 1NT.

- **2/1's suite copies SAYC's** (`systems/two-over-one/conformance/sayc-*.conf`,
  less the cases 2/1 plays differently), so a case changed in one suite has to
  be changed in the other. A system could include another's cases and drop the
  ones it overrides, once a third system makes the copying worth replacing.

## play — card-play strategies

- **Bidding inferences in imagined deals.** `imagining` deals the unseen cards
  knowing only the play. The `when` of every call in the auction narrows each
  hidden hand; views need the auction, and `sample_deal` needs to honour it.
- **Conventions chosen at the seat.** A strategy's conventions are chosen
  when it is compiled. Chosen when a seat is set up instead, compiled
  strategies would keep references to the terms, and each runtime would bind
  them to the partnership's conventions: one compiled strategy for every
  choice, both partners reading the same signals whatever strategies they
  play, each imagined seat in a look-ahead playing its own side's conventions,
  and the opponents' conventions known, as they are disclosed at the table.
- **Conventions in the simulator.** A `Team` names the conventions its
  partnership plays.
- **More conventions.** Count and suit-preference signals, and leads other
  than fourth best. A signal is better judged against the spots partner could
  have played than against a fixed rank.
- **Signals in imagined deals.** `imagining` ignores what partner's signals
  show about where the honours lie.
- **Declarer facts.** Rules can say little about declarer play yet: entries,
  the opponents' trumps still out, the number of losers in a suit.
- **Look-ahead speed.** `double-dummy` takes about two seconds a deal, nearly
  all of it imagining about 100,000 decisions. The runtime can treat touching
  cards in one hand as one candidate, and remember positions it has judged.
  Both change which cards are played, though not how good they are: imagined
  play draws from the same generator as the real choice, so skipping any of it
  shifts every later draw. Both runtimes would change together, and the
  conformance cases be regenerated.
- **Sampling with voids is not exactly uniform.** `sample_deal` deals each card
  in proportion to the room a seat has left, which is uniform only when no seat
  has shown out. Weight by the number of completions, or reject.
- **Scoring.** The table reports tricks; add the duplicate score of the result.
- **A second runtime**, in the app's language once that is chosen, checked with
  `playc conform`'s cases.

## sim — the simulator

- **Bid from the rules, not the export.** The export holds only auctions a
  system produces by itself, so in a match between two systems a side passes
  whenever the other makes a call its own system never makes (`bridgesim
  compare` counts these). A runtime that evaluates the compiled situations
  against any auction's state would always find a rule: an opponent's call its
  system does not make would show nothing, and a hand no rule covers at a
  position the compiler never proved would still pass. The graph would then be
  one export among several, as `playc` writes JSON and TypeScript.
- **Strategies per seat.** A team plays one strategy in both seats; nothing
  stops the two partners playing differently.
- **Batches across processes.** Boards are independent and seeded, so they can
  run in parallel with a bidder opened per process.
