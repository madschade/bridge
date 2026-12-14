# Code generation plan

`bidc build` writes, for each system, code that bids: `bid(auction, hand)` in
Python, TypeScript and Rust. It answers as `bidreader.Bidder` answers from
`bids.db` today, without the tree.

## How the generated code bids

`bidc build` writes each system as a table: its situations and rules as data
(guards, call patterns, needs for each suit the side may have agreed, effects,
what each rule says). Lean proves the table means the system: read back, it
is the system.

A runtime per language, written once, reads the table: the state and `step`,
the offers at a state, what each call shows over the universe, and the pick.
It replays the auction from the start and picks at the end: `System.bidAfter`,
which `bidc bid` runs as it is. Every call is replayed with `System.advance`,
the other side's calls the system never makes too, so the system keeps
bidding after them. The pick is the best offer the hand fits, else the
catch-all, also for a hand the seat could not hold there. Where
`System.choose` gives a call, `bidAfter` gives the same
(`System.bidAfter_of_choose`). Lean cannot prove TypeScript or Python, so each runtime is held to
`bidc bid` on thousands of cases, and kept small.

Python and Rust may instead call the Lean bidder itself, built as a shared
library (`BidLib.lean`, `lib/bidlib.c`): there, what runs is what is proved.
The browser cannot: Lean's WebAssembly build ended after v4.15.0.

## Steps

1. **A reference bidder.** `bidc bid`: (auction, hand) cases in, calls out.
   Held to `Bidder` over an export on cases drawn from the tree.
2. **The table (`Lower`).** A system as JSON, and a reader of it in Lean,
   proved to give back the system.
3. **The TypeScript runtime.** For bridgle. Held to `bidc bid`.
4. **Speed.** What each earlier call shows, worked out once per offer list
   and kept.
5. **Python** (the Lean library, or a runtime like TypeScript's), then
   **Rust**.
6. **bridgle and `model` move over**; the tree becomes a debug output.

## Progress

- [x] Step 1: `bidc bid` (`Bid/Cli/Choose.lean`) runs `System.bidAfter`.
  On `sayc-booklet`, 3,000 random cases (random positions of the export,
  random hands, a fifth with a call the export may not hold), against
  `Bidder`: every hand the seat can hold gets the same answer (425). The
  rest differ only where `Bidder` has no position (a call off the tree, a
  hand the seat cannot hold) and `bidAfter` finds a call (243).
- [x] The Lean library, a first cut: `libbidc.dylib` called from Python through
  `ctypes` gives the same answers as `bidc bid` on 300 cases, at 54 ms a
  bid. Built by hand so far (`lake build BidLib:shared Bid:shared`, then
  `clang` on `lib/bidlib.c`).
- [ ] Speed, measured on `sayc-booklet`:
  - `bidc bid` replays at about 53 ms a bid. Almost all of it is what each
    earlier call shows (`shownBy`); the offers themselves are about 2%.
  - The walk's 28,795 positions have 1,097 distinct offer lists, 16 of them
    asking where honours are (96 positions). What a call shows is its offer
    list's hands within the hands the seat can hold, so it can be worked out
    once per offer list.
