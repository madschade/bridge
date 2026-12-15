import Bid.Spec.Hands.Universe

/-!
Where a hand's top honours are: which of the ace, king and queen each suit
holds. A hand is its class and its placement; a class's placements are every
way its honours can fall across its suits.

A suit's holding is a number from 0 to 7, a bit for each of the ace (1), king
(2) and queen (4): `5` is the ace and queen. `placements c` lists the
placements of class `c`; `Placed` are the metrics read off one.
-/

namespace Bid

/-- What each suit holds of the ace, king and queen. -/
abbrev Placement := BySuit Nat

def Held.ace : Nat := 1
def Held.king : Nat := 2
def Held.queen : Nat := 4

/-- How many of the honours in `of` a holding has. -/
def Held.count (held of : Nat) : Nat :=
  [Held.ace, Held.king, Held.queen].countP fun b => held &&& b != 0 && of &&& b != 0

/-- A metric of where a hand's honours are, which its class does not say: how
many of the ace, king and queen of a suit (`top S 2+`), of its ace and king
(`ak H 1+`), or of the aces and kings outside the trump suit (`side-ak 0`). -/
inductive Placed where
  | top (s : Suit)
  | ak (s : Suit)
  | sideAk (trump : Suit)
  deriving DecidableEq, Repr, Hashable

def Placed.count : Placed → Placement → Nat
  | .top s, p => Held.count (p.get s) 7
  | .ak s, p => Held.count (p.get s) 3
  | .sideAk t, p => ((Suit.all.filter (· != t)).map fun s => Held.count (p.get s) 3).sum

/-- Every way the honours of a suit of `n` cards can fall: what they come to,
and which of the ace, king and queen they are. At most nine are spot cards. -/
def suitOptions (n : Nat) : List (Strength × Nat) :=
  let honours := [(Rank.ace, Held.ace), (.king, Held.king), (.queen, Held.queen), (.jack, 0)]
  let sets := honours.foldr (fun h acc => acc ++ acc.map (h :: ·)) [[]]
  let fits := sets.filter fun held => held.length ≤ n && n - held.length ≤ Strength.spots
  (fits.map fun held =>
    ((⟨(held.map (·.1.hcp)).sum, (held.filter (·.1 == .ace)).length,
        (held.filter (·.1 == .king)).length⟩ : Strength),
      (held.map (·.2)).foldl (· ||| ·) 0)).eraseDups

/-- The placements of every hand of a shape, grouped by strength: built a suit
at a time, each strength so far added to each way the next suit can fall. -/
def placementsByStrength (shape : BySuit Nat) : List (Strength × List (List Nat)) :=
  shape.toList.foldl (init := [(⟨0, 0, 0⟩, [[]])]) fun acc n =>
    let grown := acc.flatMap fun (s, helds) => (suitOptions n).map fun (t, h) =>
      (s.add t, helds.map (· ++ [h]))
    grown.foldl (init := []) fun out (s, helds) =>
      match out.find? (·.1 == s) with
      | some _ => out.map fun (s', hs) => if s' == s then (s', hs ++ helds.filter (!hs.contains ·)) else (s', hs)
      | none => out ++ [(s, helds.eraseDups)]

/-- The placements of class `c`, given those of its shape by strength. -/
def placementsAt (byStrength : List (Strength × List (List Nat))) (c : HandClass) :
    List Placement :=
  let strength : Strength := ⟨c.hcp, c.aces, c.kings⟩
  match byStrength.find? (·.1 == strength) with
  | some (_, helds) => helds.filterMap fun
      | [cl, d, h, s] => some ⟨cl, d, h, s⟩
      | _ => none
  | none => []

/-- Every placement a hand of class `c` can have. -/
def placements (c : HandClass) : List Placement := placementsAt (placementsByStrength c.shape) c

end Bid
