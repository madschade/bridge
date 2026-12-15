import Bid.Spec.Bridge.Hand
import Bid.Spec.Hands.BySuit

/-!
`HandClass`: a hand reduced to its shape, its HCP, and how many aces and kings
it holds. `Hand.toClass` reduces a hand; every quantity a metric measures is
defined here on the class.

A balanced 15-count with a four-card spade suit and one ace and one king is
`⟨⟨3, 3, 3, 4⟩, 15, 1, 1⟩`.
-/

namespace Bid

structure HandClass where
  shape : BySuit Nat
  hcp : Nat
  aces : Nat
  kings : Nat
  deriving DecidableEq, Repr, Hashable, Inhabited

def Hand.toClass (h : Hand) : HandClass :=
  ⟨BySuit.ofFn h.length, h.hcp, h.aces, h.kings⟩

namespace HandClass

def length (c : HandClass) (s : Suit) : Nat := c.shape.get s

/-- The four lengths, clubs first. -/
def lengths (c : HandClass) : List Nat := c.shape.toList

def shortest (c : HandClass) : Nat := c.lengths.foldl min handSize

def longest (c : HandClass) : Nat := c.lengths.foldl max 0

/-- Suits exactly two long. -/
def doubletons (c : HandClass) : Nat := (c.lengths.filter (· == 2)).length

/-- One point for each card past four in any suit. -/
def lengthPoints (c : HandClass) : Nat := (c.lengths.map (· - 4)).sum

def totalPoints (c : HandClass) : Nat := c.hcp + c.lengthPoints

/-- What a short side suit is worth to a dummy with `trumps` trumps: with four
or more a void 5, a singleton 3, a doubleton 1; with three, 3, 2 and 1. -/
def shortness (trumps : Nat) : Nat → Nat
  | 0 => if trumps ≥ 4 then 5 else 3
  | 1 => if trumps ≥ 4 then 3 else 2
  | 2 => 1
  | _ => 0

/-- Dummy points for shortness outside the trump suit; none with two trumps or
fewer, since there is no fit to ruff with. The trump suit, three or more long,
scores nothing itself. -/
def shortSuitPoints (c : HandClass) (trump : Suit) : Nat :=
  let trumps := c.length trump
  if trumps ≤ 2 then 0 else (c.lengths.map (shortness trumps)).sum

def supportPoints (c : HandClass) (trump : Suit) : Nat := c.hcp + c.shortSuitPoints trump

/-- The longest and second-longest of some lengths. -/
def topTwo (ls : List Nat) : Nat × Nat :=
  ls.foldl (init := (0, 0)) fun (a, b) x =>
    if x ≥ a then (x, a) else if x ≥ b then (a, x) else (a, b)

/-- HCP plus the lengths of the two longest suits. -/
def ruleOf20 (c : HandClass) : Nat :=
  let (a, b) := topTwo c.lengths
  c.hcp + a + b

/-- The HCP of the queens and jacks. -/
def queensJacks (c : HandClass) : Nat :=
  c.hcp - Rank.ace.hcp * c.aces - Rank.king.hcp * c.kings

/-- No void, no singleton, at most one doubleton: 4333, 4432, 5332. -/
def balanced (c : HandClass) : Bool := c.shortest ≥ 2 && c.doubletons ≤ 1

example : (⟨⟨3, 3, 3, 4⟩, 15, 1, 1⟩ : HandClass).balanced = true := by decide
example : (⟨⟨1, 3, 4, 5⟩, 11, 1, 1⟩ : HandClass).balanced = false := by decide
example : (⟨⟨2, 2, 4, 5⟩, 11, 1, 1⟩ : HandClass).ruleOf20 = 20 := by decide
example : (⟨⟨0, 3, 4, 6⟩, 10, 1, 1⟩ : HandClass).supportPoints .spades = 15 := by decide
example : (⟨⟨0, 3, 4, 6⟩, 10, 1, 1⟩ : HandClass).totalPoints = 12 := by decide

end HandClass

end Bid
