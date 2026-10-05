# TODO

## ⚠️ KNOWN MISSTATEMENTS OF SAYC — FIX BEFORE WRITING NEW CHAPTERS ⚠️

These are places where the system **says something SAYC does not**. A gap is
honest; these are not. Each one also skews every rule built on top of it,
including the `team-` totals the general chapters rely on.

Checked against the ACBL Standard Yellow Card booklet (rev. April 2003 —
read it online: https://www.bridgehands.com/Conventions/SAYC_System_Notes.pdf).

**Still differs from the booklet:**

- **Grand Slam Force and cuebid slam tries** are not written; slam is asked
  for with Blackwood or Gerber and otherwise bid by count.
- **The defenders after our redouble** (an SOS or to-play redouble) have no
  rules.
- **Opener's rebid when the opponents overcall partner's response above the
  one level** (`1C P 1H 2S`): a gap. At the one level the uncontested
  structure applies; the pass and the double the overcall makes available are
  not written.
- **After a Jacoby transfer:** a new suit in the other major is not written
  (the minors are).

Not SAYC, so deliberately absent: lead-directing doubles of their artificial
bids (Stayman, transfers, a 2♣ waiting bid). The defender passes there.

Accepted simplifications, stated in the source and the README rather than
hidden: third/fourth-seat openings use first-seat rules; a passed hand's calls
keep their unpassed meanings; `balanced` admits 5-4-2-2.

## How to read the gap report

`bidc check` prints two warnings, and both are work to do:

- **"position(s) have no rule"** — nothing describes the position.
- **"position(s) leave some hands without a call"** — a rule set without
  `cover` applies but does not answer every hand. Today that is the strong
  responses to 1♣/1♦ (see below).

## Consumers

- **The website must strip leading passes before looking up a path.** The
  graph starts at the opening: `P/1S/...` is not in `bids.json`, because it is
  the same as `1S/...` from the next seat. The site's lookup (separate repo)
  needs to drop leading `P` segments first.

## bid — the language and compiler

- **`then` / `contested` do nothing.** Both attributes are parsed
  (`bid/src/bidc/decl.py`, `CallRule`) but the expander never reads them; what
  follows a call is chosen by `on` situation dispatch alone. Either wire them
  into `Expander` or remove them from the language, the editor grammar and the
  built-in `pass-out` block (which is unreachable as a result).
  `test_deck_size_bounds_what_a_seat_can_hold` depends on `then` and so passes
  vacuously; rewrite its fixture with an `on` situation.
- **The editor grammar highlights declarations that do not exist.**
  `bid/editors/vscode/syntaxes/bid.tmLanguage.json` treats `interference`,
  `wrong` and `import` as declaration keywords; the parser accepts only
  `system`, `def`, `ladder`, `block`, `open` and `on`.
- **`bidc build` reports a file it does not write.** It prints
  `wrote out/<id>/conventions.json`, but nothing writes that file. Either emit
  it (every `@convention` id the graph uses) or drop the line.
- **The gap report ranks by position count, not by severed subtree.** A hole at
  depth 2 cuts off far more than one at depth 10 but counts the same.
- **One gap signature can hide several situations.** `responder, contested,
  turn 2` says which `on` guard to write, but may cover genuinely different
  auctions.
- **`doubletons` range.** Add a `when` key for it, in bidc and in the app's
  matcher together, so `balanced` can exclude 5-4-2-2.

## bid — the SAYC system

- **Write the remaining situations.** `bidc check` lists every position no
  situation describes, grouped by the situation to write.
- **Opener's third call after responder answers a reverse** (`1C P 1H P 2D P
  2H P`, `… 2N P`, `… 3D P`): not written. Responder's answer is
  (`70-responder-rebid.bid`), and a jump shift continues through the general
  game-forcing chapter (`65-placing-the-contract.bid`).
- **After a transfer in a 2C auction, a balanced five-card major** should offer
  3NT as a choice of games; responder always raises today.
- **`sp` is not SAYC's dummy count.** The compiler's support points count a
  void as 5 and a singleton as 3 whatever the trump length; SAYC counts 3/2/1
  with only three trumps. Changing it means changing `supportPoints` in the
  app's matcher too (the soundness invariant).
- **A doubled 2NT.** After a doubled 1NT the conventional responses stay on, as
  SAYC says; the same is not yet written for 2NT.
- **Opener after the opponents come in** (`85-competitive.bid`, both after a
  suit overcall and after a notrump overcall) describes only the common cases;
  complete them and add `cover`.
- **Opener after a negative double when LHO bids again** (`1C 1S X 2S`): a
  free bid, not written. The forced case (LHO passes) is.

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
