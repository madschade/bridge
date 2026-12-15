import Bid.Spec.Bridge.Suit

/-!
Calls: a bid of a level and strain, pass, double or redouble. Bids are ordered
by `rank`, 1C lowest and 7NT highest.
-/

namespace Bid

/-- The highest level a bid can name. -/
def maxLevel : Nat := 7

structure Bid where
  level : Nat
  strain : Strain
  valid : 1 ≤ level ∧ level ≤ maxLevel
  deriving DecidableEq, Hashable

namespace Bid

instance : Repr Bid where
  reprPrec b _ := repr b.level ++ " " ++ repr b.strain

/-- Order among bids: 1C is 0, 7NT is 34. -/
def rank (b : Bid) : Nat := (b.level - 1) * 5 + b.strain.order

theorem rank_injective {a b : Bid} (h : a.rank = b.rank) : a = b := by
  obtain ⟨la, sa, ⟨ha1, ha7⟩⟩ := a
  obtain ⟨lb, sb, ⟨hb1, hb7⟩⟩ := b
  simp only [rank] at h
  have oa := sa.order_lt
  have ob := sb.order_lt
  have hl : la = lb := by omega
  have hs : sa.order = sb.order := by omega
  subst hl
  have := Strain.order_injective hs
  subst this
  rfl

/-- Does the bid reach game in its strain? -/
def reachesGame (b : Bid) : Bool := b.level ≥ b.strain.gameLevel

/-- Every bid, lowest first. -/
def all : List Bid :=
  (List.range maxLevel).flatMap fun i =>
    Strain.all.filterMap fun t =>
      if h : 1 ≤ i + 1 ∧ i + 1 ≤ maxLevel then some ⟨i + 1, t, h⟩ else none

end Bid

inductive Call where
  | bid (b : Bid)
  | pass
  | double
  | redouble
  deriving DecidableEq, Hashable

namespace Call

instance : Repr Call where
  reprPrec
    | bid b, _ => repr b
    | pass, _ => "pass"
    | double, _ => "X"
    | redouble, _ => "XX"

/-- The call as an auction path writes it: `1H`, `3N`, `P`, `X`, `XX`. -/
def segment : Call → String
  | bid b =>
    let strain := match b.strain with
      | .suit .clubs => "C" | .suit .diamonds => "D" | .suit .hearts => "H"
      | .suit .spades => "S" | .notrump => "N"
    s!"{b.level}{strain}"
  | pass => "P"
  | double => "X"
  | redouble => "XX"

/-- Anything but a pass. -/
def acts : Call → Bool
  | pass => false
  | _ => true

def isBid : Call → Bool
  | bid _ => true
  | _ => false

end Call

end Bid
