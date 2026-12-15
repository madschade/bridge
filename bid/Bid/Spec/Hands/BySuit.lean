import Bid.Spec.Bridge.Suit

/-!
`BySuit α`: one value for each suit, such as a hand's shape, `⟨2, 3, 3, 5⟩`
with five spades. Fields are clubs first.
-/

namespace Bid

structure BySuit (α : Type) where
  clubs : α
  diamonds : α
  hearts : α
  spades : α
  deriving DecidableEq, Repr, Hashable, Inhabited

namespace BySuit

variable {α β : Type}

def get (b : BySuit α) : Suit → α
  | .clubs => b.clubs
  | .diamonds => b.diamonds
  | .hearts => b.hearts
  | .spades => b.spades

def ofFn (f : Suit → α) : BySuit α := ⟨f .clubs, f .diamonds, f .hearts, f .spades⟩

def map (f : α → β) (b : BySuit α) : BySuit β := ofFn (f ∘ b.get)

/-- The four values, clubs first. -/
def toList (b : BySuit α) : List α := [b.clubs, b.diamonds, b.hearts, b.spades]

@[simp] theorem get_ofFn (f : Suit → α) (s : Suit) : (ofFn f).get s = f s := by
  cases s <;> rfl

theorem toList_eq_map (b : BySuit α) : b.toList = Suit.all.map b.get := rfl

end BySuit

end Bid
