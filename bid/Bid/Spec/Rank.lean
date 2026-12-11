/-!
The thirteen ranks, two to ace, and the high-card points of each.
-/

namespace Bid

inductive Rank where
  | two | three | four | five | six | seven | eight | nine | ten
  | jack | queen | king | ace
  deriving DecidableEq, Repr, Inhabited, Hashable

namespace Rank

def all : List Rank :=
  [two, three, four, five, six, seven, eight, nine, ten, jack, queen, king, ace]

theorem mem_all (r : Rank) : r ∈ all := by cases r <;> simp [all]

/-- High-card points: ace 4, king 3, queen 2, jack 1, the rest 0. -/
def hcp : Rank → Nat
  | ace => 4 | king => 3 | queen => 2 | jack => 1
  | _ => 0

end Rank

end Bid
