import Bid.Spec.Bridge.Suit
import Bid.Spec.Bridge.Rank

/-!
Cards and hands. A hand is thirteen different cards. What a rule measures on a
hand (its length in a suit, its HCP, which honours it holds) is defined here,
on the cards themselves.
-/

namespace Bid

structure Card where
  suit : Suit
  rank : Rank
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- Cards in a hand. -/
def handSize : Nat := 13

/-- Cards of each rank in the deck. -/
def perRank : Nat := 4

structure Hand where
  cards : List Card
  nodup : cards.Nodup
  size : cards.length = handSize

namespace Hand

/-- Cards held in a suit. -/
def length (h : Hand) (s : Suit) : Nat :=
  (h.cards.filter (·.suit == s)).length

/-- High-card points. -/
def hcp (h : Hand) : Nat :=
  (h.cards.map (·.rank.hcp)).sum

/-- How many cards of a rank. -/
def count (h : Hand) (r : Rank) : Nat :=
  (h.cards.filter (·.rank == r)).length

def aces (h : Hand) : Nat := h.count .ace
def kings (h : Hand) : Nat := h.count .king

/-- Does the hand hold this card? -/
def holds (h : Hand) (c : Card) : Bool := h.cards.contains c

end Hand

end Bid
