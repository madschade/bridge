import Bid.Spec.Hands.Class

/-!
Metrics: the numbers a constraint bounds. `measure` reads one off a hand class:
`(Metric.length .spades).measure c` is the class's spade length.
-/

namespace Bid

inductive Metric where
  | hcp
  | totalPoints
  | supportPoints (trump : Suit)
  | ruleOf20
  | length (s : Suit)
  | shortness
  | doubletons
  | aces
  | kings
  | queensJacks
  deriving DecidableEq, Repr, Hashable

namespace Metric

def measure : Metric → HandClass → Nat
  | hcp, c => c.hcp
  | totalPoints, c => c.totalPoints
  | supportPoints t, c => c.supportPoints t
  | ruleOf20, c => c.ruleOf20
  | length s, c => c.length s
  | shortness, c => c.shortest
  | doubletons, c => c.doubletons
  | aces, c => c.aces
  | kings, c => c.kings
  | queensJacks, c => c.queensJacks

/-- A metric of a real hand: of its class. -/
def ofHand (m : Metric) (h : Hand) : Nat := m.measure h.toClass

end Metric

end Bid
