/-!
Suits and strains. A suit is one of the four; a strain is what a bid names, a
suit or notrump. Both are listed lowest first, clubs to spades, then notrump.
-/

namespace Bid

inductive Suit where
  | clubs | diamonds | hearts | spades
  deriving DecidableEq, Repr, Inhabited, Hashable

namespace Suit

def all : List Suit := [clubs, diamonds, hearts, spades]

theorem mem_all (s : Suit) : s ∈ all := by cases s <;> simp [all]

/-- Rank among the suits: clubs 0 to spades 3. -/
def order : Suit → Nat
  | clubs => 0 | diamonds => 1 | hearts => 2 | spades => 3

def isMajor : Suit → Bool
  | hearts | spades => true
  | clubs | diamonds => false

def letter : Suit → Char
  | clubs => 'C' | diamonds => 'D' | hearts => 'H' | spades => 'S'

end Suit

inductive Strain where
  | suit (s : Suit)
  | notrump
  deriving DecidableEq, Repr, Inhabited, Hashable

namespace Strain

def all : List Strain := Suit.all.map suit ++ [notrump]

theorem mem_all (t : Strain) : t ∈ all := by
  cases t with
  | suit s => cases s <;> simp [all, Suit.all]
  | notrump => simp [all]

/-- Rank among strains at one level: clubs 0 to notrump 4. -/
def order : Strain → Nat
  | suit s => s.order
  | notrump => 4

/-- The lowest level that scores a game: 3 in notrump, 4 in a major, 5 in a minor. -/
def gameLevel : Strain → Nat
  | notrump => 3
  | suit s => if s.isMajor then 4 else 5

theorem order_lt (t : Strain) : t.order < 5 := by
  cases t with
  | suit s => cases s <;> decide
  | notrump => decide

theorem order_injective {a b : Strain} (h : a.order = b.order) : a = b := by
  rcases a with ⟨_ | _ | _ | _⟩ | _ <;> rcases b with ⟨_ | _ | _ | _⟩ | _ <;>
    first | rfl | simp [order, Suit.order] at h

end Strain

end Bid
