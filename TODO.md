# TODO

## ⚠️ KNOWN MISSTATEMENTS OF SAYC — FIX BEFORE WRITING NEW CHAPTERS ⚠️

These are places where the system **says something SAYC does not**. A gap is
honest; these are not. Each one also skews every rule built on top of it,
including the `team-` totals the general chapters rely on.

Checked against the ACBL Standard Yellow Card booklet (rev. April 2003 —
read it online: https://www.bridgehands.com/Conventions/SAYC_System_Notes.pdf).

**Still differs from the booklet:**

- **Missing responses to a major:** strong jump shifts (slam invitation) and
  3NT (15-17 balanced, two-card support).
- **Missing over 1NT:** 2♠ as a relay to 3♣ for a minor-suit sign-off; 3♣/3♦
  invitational with a six-card suit; 3♥/3♠ slam interest with six; 4♣ Gerber
  (also over 2NT and over notrump rebids); opener's jump acceptance of a
  transfer with 17 and four trumps; responder's continuations after a
  transfer (2NT/3M invitational, new suit game forcing, 3NT choice of games).
- **Missing over 2NT/3NT openings:** transfers (3♦/3♥, 4♦/4♥) and Stayman over
  3NT.
- **Missing defensive conventions:** Michaels cuebid, the unusual 2NT jump
  overcall, the cuebid response to an overcall (asks about the overcall's
  quality), and 2NT asking for advancer's minor after a Michaels cuebid.
- **Takeout double of our opening:** SAYC's responses — new suit at the one
  level forcing, 2♣ non-forcing, 2NT a limit raise or better, redouble 10+,
  jump raise preemptive, jump shift weak — need checking against
  `85-competitive.bid`.
- **Redouble meanings** (penalty, strength over a takeout double, SOS) and
  doubles of their conventions (10+ points).
- **Slam bidding:** Blackwood with step responses, 5NT for kings, Grand Slam
  Force; responder's follow-ups to opener's Jacoby answer.
- **Weak two:** a new suit in response is forcing one round and shows five+.

Accepted simplifications, stated in the source and the README rather than
hidden: third/fourth-seat openings use first-seat rules; a passed hand's calls
keep their unpassed meanings; `balanced` admits 5-4-2-2.

## How to read the gap report

`bidc check` prints two warnings, and both are work to do:

- **"position(s) have no rule"** — nothing describes the position.
- **"position(s) leave some hands without a call"** — a rule set without
  `cover` applies but does not answer every hand. Today that is the `at-game`
  pass in `70-responder-rebid.bid`, which deliberately leaves slam-capable
  hands unanswered until slam bidding exists.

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

- **Strong responses to a one-level opening.** Strong jump shifts and strong
  raises of a minor are missing, so 18+ responding hands with no second suit
  over 1♣/1♦ have no call (reported as "leave some hands without a call").

- **Write the remaining situations.** `bidc check` lists every position no
  situation describes, grouped by the situation to write.
- **Slam bidding.** Blackwood / keycard asks and cuebidding have no rules. Hands
  that could make slam once partner has bid game are reported as unanswered
  (see "leave some hands without a call"), not told to pass.
- **Responder's second call after opener's new-suit rebid** (preference,
  raising the second suit, answering a reverse or a jump shift). Opener's rebid
  is complete; what follows it is the largest uncontested gap.
- **The overcaller's answer when advancer's call is forcing** (a cuebid, a new
  suit) is reported as a gap.
- **Balancing in the pass-out seat.** A defender's later turns pass while the
  opponents' auction is live (that is SAYC); in the pass-out seat, where
  passing ends the auction low, balancing applies and is not written. Those
  positions are reported as gaps.
- **`sp` is not SAYC's dummy count.** The compiler's support points count a
  void as 5 and a singleton as 3 whatever the trump length; SAYC counts 3/2/1
  with only three trumps. Changing it means changing `supportPoints` in the
  app's matcher too (the soundness invariant).
- **2♣ Stayman over partner's 1NT overcall.** It is the only convention SAYC
  uses there (no transfers). Without it, chapter 1 answers the advancer with
  plain notrump raises.
- **A doubled 1NT/2NT.** In SAYC, Stayman and transfers stay on after a
  double; after a bid they are off, and a cuebid stands in for Stayman. Chapter
  1 deliberately does not apply to doubled contracts, so these are gaps.
- **Opener after the opponents come in** (`85-competitive.bid`, both after a
  suit overcall and after a notrump overcall) describes only the common cases;
  complete them and add `cover`.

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
