import Bid.Spec.Hands.Class

/-!
The universe: every hand class some hand has, in a fixed order. A class's index
in `HandClass.all` is its bit in a mask.

Classes are listed by shape, then by strength. A suit of `n` cards holds some
of the ace, king, queen and jack and at most nine spot cards, so its possible
strengths are those of the honour sets that fit; a shape's are the sums of one
strength from each of its suits.
-/

namespace Bid

/-- What a hand's honours come to: HCP, and how many aces and kings. -/
structure Strength where
  hcp : Nat
  aces : Nat
  kings : Nat
  deriving DecidableEq, Repr, Hashable

namespace Strength

def add (a b : Strength) : Strength := ⟨a.hcp + b.hcp, a.aces + b.aces, a.kings + b.kings⟩

/-- High-card points in the deck. -/
def deckHcp : Nat := (Rank.all.map Rank.hcp).sum * perRank

/-- Spot cards in a suit: two to ten. -/
def spots : Nat := 9

/-- A strength's place in `index` order: by HCP, then aces, then kings. -/
def index (s : Strength) : Nat := (s.hcp * (perRank + 1) + s.aces) * (perRank + 1) + s.kings

def ofIndex (i : Nat) : Strength :=
  ⟨i / ((perRank + 1) * (perRank + 1)), i / (perRank + 1) % (perRank + 1), i % (perRank + 1)⟩

/-- One more than the largest index a hand's strength can have. -/
def indices : Nat := (deckHcp + 1) * (perRank + 1) * (perRank + 1)

/-- The strengths a suit of `n` cards can hold, without repeats. -/
def ofSuit (n : Nat) : List Strength :=
  let honours := [Rank.ace, .king, .queen, .jack]
  let sets := honours.foldr (fun r acc => acc ++ acc.map (r :: ·)) [[]]
  let fits := sets.filter fun held => held.length ≤ n && n - held.length ≤ spots
  (fits.map fun held =>
    (⟨(held.map Rank.hcp).sum, (held.filter (· == .ace)).length,
      (held.filter (· == .king)).length⟩ : Strength)).eraseDups

/-- Every sum of one strength from `xs` and one from `ys`, without repeats, in
`index` order. -/
def sums (xs ys : List Strength) : List Strength :=
  let seen := xs.foldl (init := Array.replicate indices false) fun seen x =>
    ys.foldl (init := seen) fun seen y => seen.set! (x.add y).index true
  (List.range indices).filterMap fun i => if seen[i]! then some (ofIndex i) else none

end Strength

/-- Every shape: four lengths, clubs first, that make a hand. -/
def shapes : List (BySuit Nat) :=
  (List.range (handSize + 1)).flatMap fun c =>
    (List.range (handSize + 1 - c)).flatMap fun d =>
      (List.range (handSize + 1 - c - d)).map fun h => ⟨c, d, h, handSize - c - d - h⟩

/-- The strengths a hand of this shape can hold, in `index` order. -/
def strengths (shape : BySuit Nat) : List Strength :=
  shape.toList.foldl (fun acc n => Strength.sums acc (Strength.ofSuit n)) [⟨0, 0, 0⟩]

/-- Every hand class, in index order. Irreducible, so that proofs treat it as an
array of unknown contents and never evaluate it. -/
@[irreducible] def HandClass.all : Array HandClass :=
  (shapes.flatMap fun shape =>
    (strengths shape).map fun s => ⟨shape, s.hcp, s.aces, s.kings⟩).toArray

theorem shapes_length : shapes.length = 560 := by native_decide

theorem HandClass.all_size : HandClass.all.size = 93692 := by native_decide

end Bid
