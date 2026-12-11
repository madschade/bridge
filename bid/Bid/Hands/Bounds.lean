import Bid.Hands.Table

/-!
Bounds: what a set of hand classes is known to hold, read off its mask. The
least, most and median HCP; the fewest cards in each suit; the least, most and
median support points with each suit as trump; and, for each count of aces and
kings some class holds, the fewest HCP its queens and jacks come to.

The median is over the classes in the mask: the value at which half of them,
counted by value, lie below.
-/

namespace Bid

/-- The values a set of hands holds: the least, the most, and the median. -/
structure Spread where
  lo : Nat
  hi : Nat
  mid : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Hands with `aces` aces and `kings` kings hold at least `qj` HCP in queens
and jacks. -/
structure QjFloor where
  aces : Nat
  kings : Nat
  qj : Nat
  deriving DecidableEq, Repr

structure Bounds where
  hcp : Spread
  minLength : BySuit Nat
  sp : BySuit Spread
  qjFloors : List QjFloor
  deriving Repr, Inhabited

/-- HCP of the queens and jacks in the deck. -/
def qjHcp : Nat := (Rank.queen.hcp + Rank.jack.hcp) * perRank

/-- The most support points a class can have, plus one. -/
def spValues : Nat := 53

/-- The spread of values counted in `counts`, where `counts[v]` is how many
classes have value `v`; none when it counts none. -/
def Spread.ofCounts (counts : Array Nat) : Option Spread :=
  let present := (List.range counts.size).filter fun v => counts[v]! > 0
  match present.head?, present.getLast? with
  | some lo, some hi =>
    let total := (counts.toList.sum : Nat)
    -- The first value at which at least half the classes have been counted.
    let mid := (List.range counts.size).foldl (init := (none, 0)) (fun (acc : Option Nat × Nat) v =>
      match acc with
      | (some m, seen) => (some m, seen)
      | (none, seen) =>
        let seen := seen + counts[v]!
        if 2 * seen ≥ total then (some v, seen) else (none, seen))
    some ⟨lo, hi, mid.1.getD (counts.size - 1)⟩
  | _, _ => none

namespace Mask

/-- How many classes in the mask have each value of `metric`, up to `values`. -/
def counts (m : Nat) (metric : Metric) (values : Nat) : Array Nat :=
  let of := valuesOf metric
  (members m HandClass.all.size).foldl (init := Array.replicate values 0) fun acc i =>
    let v := of.getD i 0
    if v < values then acc.modify v (· + 1) else acc

/-- What one pass over a mask gathers for `bounds`: how many classes have each
HCP, and each support-point count with each suit as trump (by suit order); the
fewest cards in each suit; and the fewest HCP in queens and jacks of the
classes with each count of aces and kings, at `aces * (perRank + 1) + kings`. -/
structure Tally where
  hcp : Array Nat
  sp : Array (Array Nat)
  minLength : Array (Option Nat)
  qj : Array (Option Nat)

/-- The bounds of a mask; none for an empty one. -/
def bounds (m : Nat) : Option Bounds := do
  let counts := perRank + 1
  let hcpOf := valuesOf .hcp
  let spOf := Suit.all.toArray.map fun t => valuesOf (.supportPoints t)
  let lengthOf := Suit.all.toArray.map fun t => valuesOf (.length t)
  let acesOf := valuesOf .aces
  let kingsOf := valuesOf .kings
  let qjOf := valuesOf .queensJacks
  let bump (a : Array Nat) (v : Nat) := if v < a.size then a.modify v (· + 1) else a
  let low (o : Option Nat) (v : Nat) : Option Nat := some ((o.map (Min.min · v)).getD v)
  let start : Tally :=
    ⟨Array.replicate (Strength.deckHcp + 1) 0, Array.replicate Suit.all.length (Array.replicate spValues 0),
      Array.replicate Suit.all.length none, Array.replicate (counts * counts) none⟩
  let t := (members m HandClass.all.size).foldl (init := start) fun t i =>
    let at_ (vs : Array Nat) := vs.getD i 0
    { hcp := bump t.hcp (at_ hcpOf)
      sp := Nat.fold Suit.all.length (init := t.sp) fun k _ sp =>
        sp.modify k fun a => bump a (at_ (spOf.getD k #[]))
      minLength := Nat.fold Suit.all.length (init := t.minLength) fun k _ ls =>
        ls.modify k fun o => low o (at_ (lengthOf.getD k #[]))
      qj := t.qj.modify (at_ acesOf * counts + at_ kingsOf) fun o => low o (at_ qjOf) }
  let hcp ← Spread.ofCounts t.hcp
  let sp (s : Suit) := (Spread.ofCounts (t.sp.getD s.order #[])).getD ⟨0, 0, 0⟩
  let minLength (s : Suit) := (t.minLength.getD s.order none).getD 0
  let floors := (List.range counts).flatMap fun a => (List.range counts).filterMap fun k =>
    (t.qj.getD (a * counts + k) none).map fun qj => ⟨a, k, qj⟩
  pure ⟨hcp, BySuit.ofFn minLength, BySuit.ofFn sp, floors⟩

end Mask

end Bid
