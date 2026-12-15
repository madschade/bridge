import Bid.Spec.Hands.Universe
import Bid.Spec.Hands.Metric

/-!
Sets of hand classes, written as masks: class `i` is `HandClass.all[i]`, and
is in mask `m` when bit `i` of `m` is set. What a set holds is read class by
class: the classes in it (`Mask.classesIn`) and their values
(`Mask.valuesIn`). The shapes of what a set is known to hold: `Spread`,
`QjFloor`, `Bounds`.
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

namespace Mask

/-- The mask with bits `0, …, n - 1`. -/
def below (n : Nat) : Nat := 2 ^ n - 1

/-- Every hand class. -/
def full : Nat := below HandClass.all.size

/-- The classes in mask `m`. -/
def classesIn (m : Nat) : List Nat := (List.range HandClass.all.size).filter (m.testBit ·)

/-- The values of `metric` over the classes in mask `m`. -/
def valuesIn (metric : Metric) (m : Nat) : List Nat := (classesIn m).map fun i => metric.measure HandClass.all[i]!

/-- For each count of aces and kings some class in mask `m` holds, the fewest
HCP in queens and jacks among those classes. -/
def qjFloorsOf (m : Nat) : List QjFloor :=
  (List.range (perRank + 1)).flatMap fun a => (List.range (perRank + 1)).filterMap fun k =>
    (((classesIn m).filter fun i => HandClass.all[i]!.aces == a && HandClass.all[i]!.kings == k).map
      fun i => HandClass.all[i]!.queensJacks).min?.map fun qj => ⟨a, k, qj⟩

end Mask

end Bid
