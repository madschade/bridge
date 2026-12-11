# TODO

## bid — the compiler and its systems

- **Resolve sayc's departures from the booklet.** `sayc-booklet` holds what the
  booklet states, and `sayc` plays as it did before the split by undoing each
  change in `systems/sayc/10-booklet-departures.bid`. After the rollout, each
  `# TODO:` there either goes (sayc takes the booklet's version) or stays as a
  choice sayc makes.
- **A check that completion only adds.** At every position `sayc-booklet`
  reaches, each of its calls shows the same hands in `sayc`.
- **Vulnerability.** Positions do not know it, and hands have no measure of
  playing tricks, so the booklet's preempts (within two, three or four tricks
  of the bid by vulnerability) are sized by HCP and length instead.
- **Bound the memory a build uses.** `bidc check` and `build` start one worker
  per CPU by default, and each holds its own share of the graph, so a full
  system build can take most of the machine's RAM; two or three at once exhaust
  it and get killed. The default worker count, or each worker's memory, needs a
  limit.
- **`check` as part of `build`, and incremental.** `check` is `build` without
  writing, so it can be a flag on `build`'s one walk. Its diagnostics can be
  cached per position, keyed by the position's situations and rules, so that
  editing one rule set rechecks only the positions it reaches. Each
  per-position check can be stated as a property, with the checker proved to
  report nothing exactly when it holds. Lean's `check` is still slower than
  `bidc check` on `sayc` (169 s to 116 s; DESIGN.md).
- **Witnesses in the partial-set report.** At a position whose hands are split
  by placement, the "hands left" witnesses read placement bit positions as
  class numbers, so they can name hands the seat cannot hold. Lean's `bidc`
  reproduces this (`Universe.flat` in `bid/Bid/Build/Check.lean`) to match the
  Python output; fix both together once the Python is deleted.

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
- **Scoring.** `playc play` reports tricks; add the duplicate score of the result.
- **A second runtime**, in the app's language once that is chosen, checked with
  `playc conform`'s cases.

## score — scoring

- **Scoring methods, checked against the laws.** `Chicago` follows one reading
  of the rules, unchecked against an authority: dealer's side vulnerable on
  deals 2 and 3, part-scores carried until either side makes game, 100 for a
  part-score on deal 4 that is not a game, a passed-out deal dealt again, no
  honours. Each of those differs between clubs and books. Check them against
  the laws (ACBL's Chicago rules, the Laws of Rubber Bridge), make the
  variants options, and add rubber bridge, honours, and matchpoints and IMPs
  across a set of boards. Test every method against worked examples from the
  source, not against this code.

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
