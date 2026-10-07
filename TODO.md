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
fails if one starts passing; today there is one (responder's answer to a
double of 2C, which the defenders never make). Add a case before changing an
agreement.

Not SAYC, so deliberately absent: doubles of their artificial bids, lead-directing
or takeout (Stayman, transfers, a strong 2♣ opening, a 2♦ waiting bid). The
defender passes there, or overcalls a strong 2♣ naturally with a six-card suit.

Accepted simplifications, stated in the source and the README rather than
hidden: third/fourth-seat openings use first-seat rules; a passed hand's calls
keep their unpassed meanings.

## How to read the gap report

`bidc check` prints two warnings, and both are work to do:

- **"position(s) have no rule"** — nothing describes the position.
- **"position(s) leave some hands without a call"** — a rule set without
  `cover` applies but does not answer every hand.

Both are at zero for SAYC (2026-10-05): every auction the system generates
ends, within the 40-call safety limit, with 0 errors and 0 warnings.

## Consumers

- **The website must strip leading passes before looking up a path.** The
  graph starts at the opening: `P/1S/...` is not in `bids.json`, because it is
  the same as `1S/...` from the next seat. The site's lookup (separate repo)
  needs to drop leading `P` segments first.

## bid — the language and compiler

- **The gap report ranks by position count, not by severed subtree.** A hole at
  depth 2 cuts off far more than one at depth 10 but counts the same.
- **One gap signature can hide several situations.** `responder, contested,
  turn 2` says which `on` guard to write, but may cover genuinely different
  auctions.

## bid — the SAYC system

Every position has a rule, and every agreement the booklet states is checked
(`bidc conform`, 91 cases). What remains is not a known misstatement:

- **Responder's answer to a double of 2C** is written but unreachable: both
  sides play SAYC, which gives a double of a strong 2C no meaning, so the
  defenders never make it (a `known` conformance case).
- **Third and fourth seat** open on first-seat rules, and **a passed hand's
  calls** keep their unpassed meanings. The booklet leaves both to judgement
  ("normally", "may open lighter"); stated in the source and the README.

## bid — the 2/1 system

`systems/two-over-one` is SAYC's chapters with a game-forcing two-over-one and a
forcing 1NT response to a major. Where it still plays SAYC and most 2/1
partnerships do not:

- **Jump shifts are strong** (19+). Most 2/1 partnerships play them weak, or
  fit-showing.
- **Inside the game force, opener's rebid uses SAYC's strength bands**: the jump
  rebid of opener's suit shows 17+, 2NT a minimum balanced hand. 2/1 usually
  plays "fast arrival" (1S 2C 4S is the weakest hand) and 2NT as 12-14 or 18-19.
- **The forcing 1NT is fully forcing.** Semi-forcing (a balanced minimum may
  pass) is a common alternative; a system option, not a fix.
- **A three-card limit raise goes straight to 3M** (SAYC: 3+). In 2/1 it is
  often bid through the forcing 1NT, leaving 3M for four trumps.
- **The shared chapters' prose cites SAYC** ("SAYC: three of a suit already bid
  invites"), and 2/1 inherits it word for word. True of where the agreement
  comes from, but it reads oddly in a 2/1 export.
- **Conformance cases for shared chapters** live in each system, so an agreement
  both systems play is checked only in SAYC's suite. A module could carry cases
  every importing system runs, once there are cases written to hold for any
  range of opening.

## play — card-play strategies

- **Bidding inferences in imagined deals.** `imagining` deals the unseen cards
  knowing only the play. The `when` of every call in the auction narrows each
  hidden hand; views need the auction, and `sample_deal` needs to honour it.
- **Agreements.** Leads and carding (attitude, count, suit preference) are
  partnership agreements, declared with the bidding system. Strategies need to
  read them, and signals need facts of their own (the card partner played
  first in a suit, whether it was high or low).
- **Declarer facts.** Rules can say little about declarer play yet: entries,
  the opponents' trumps still out, the number of losers in a suit.
- **Look-ahead speed.** `double-dummy` takes seconds a deal. The runtime
  can treat touching cards in one hand as one candidate, and remember positions
  it has judged, without changing any result; both are worth doing.
- **Sampling with voids is not exactly uniform.** `sample_deal` deals each card
  in proportion to the room a seat has left, which is uniform only when no seat
  has shown out. Weight by the number of completions, or reject.
- **Scoring.** The table reports tricks; add the duplicate score of the result.
- **A second runtime**, in the app's language once that is chosen, checked with
  `playc conform`'s cases.
