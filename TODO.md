# TODO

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
- **Slam bidding.** Blackwood / keycard asks and cuebidding have no rules, so no
  auction reaches a 5-level ask; Jacoby 2NT and 2C auctions settle in game.
- **Responder's second call after opener's new-suit rebid** (preference,
  raising the second suit, answering a reverse or a jump shift). Opener's rebid
  is complete; what follows it is the largest uncontested gap.
- **A defender's later turns** (`80-competitive.bid`) default to pass. Write the
  real exceptions as more specific situations: balancing in the pass-out seat,
  and lead-directing doubles of artificial bids. Also the overcaller's answer
  when advancer's call is forcing (a cuebid, a new suit), which is reported as a
  gap.
- **Opener after the opponents come in** (`85-competitive.bid`, both after a
  suit overcall and after a notrump overcall) describes only the common cases;
  complete them and add `cover`.
