# TODO

Things that are wrong and should be fixed.

- **`sample_deal` is not uniform once a seat shows out** (play). It deals each
  card in proportion to the room a seat has left, which is uniform only when
  no seat has shown out. Weight by the number of completions, or reject.
- **Chicago scoring is unchecked** (score). It follows one reading of the
  rules (dealer's side vulnerable on deals 2 and 3, part-scores carried until
  a game, 100 for a part-score on deal 4, a passed-out deal dealt again, no
  honours), each of which differs between clubs and books. Check it against
  the laws (ACBL's Chicago rules, the Laws of Rubber Bridge), with worked
  examples from the source as tests.
- **Vulnerability** (bid). Positions do not know it, so the booklet's preempts
  (within two, three or four tricks of the bid by vulnerability) are sized by
  HCP and length instead.
- **Unreported name clashes** (bid). A `const` that is also a rule set's
  parameter or captured variable, and a `{placeholder}` in a situation that
  names neither, are not reported.
