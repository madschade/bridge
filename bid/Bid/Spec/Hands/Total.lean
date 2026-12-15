import Bid.Spec.Hands.Metric

/-!
Partnership totals as written: what the two hands hold together, and which of
partner's values a total counts on. `Bid/Hands/Team.lean` turns a total into a
constraint on this hand.
-/

namespace Bid

/-- Which of partner's values a total counts on: the least, the most, or the
median. -/
inductive Reading where
  | least | most | middle
  deriving DecidableEq, Repr

inductive Total where
  /-- `team S 8+`: our cards in the suit and partner's fewest. -/
  | length (s : Suit)
  /-- `team-hcp 25+`: our HCP and partner's. -/
  | hcp (r : Reading)
  /-- `team-sp 25+`: our support points in the trump and partner's strength. -/
  | sp (trump : Suit) (r : Reading)
  | aces
  | kings
  deriving DecidableEq, Repr

end Bid
