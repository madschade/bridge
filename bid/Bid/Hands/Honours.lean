import Bid.Hands.Table

/-!
# Honours

In: a hand's placement. Out: its honours, all that the metrics of where
honours are (`top`, `ak`, `side-ak`) read of it: in each suit, how many of the
ace, king and queen it holds, and how many of the ace and king. A hand class
with one of its honours is a refined class.

`Placed.read` reads a metric off a hand's honours, the same as `Placed.count`
off any placement with those honours (`read_of`), so a constraint holds alike
at two placements with the same honours (`Constraint.holdsWith_of`).
`honours c` is the honours of class `c`'s placements, each once; `honoursOf i`
gives them for the class at index `i`, worked out the first time they are
asked.
-/

namespace Bid

/-- In each suit, how many of the ace, king and queen, and how many of the
ace and king. -/
structure Honours where
  top : BySuit Nat
  ak : BySuit Nat
  deriving DecidableEq, Hashable, Repr

/-- The honours of a placement. -/
def Honours.of (p : Placement) : Honours :=
  ⟨p.map (Held.count · 7), p.map (Held.count · 3)⟩

/-- A metric of where honours are, read off a hand's honours. -/
def Placed.read : Placed → Honours → Nat
  | .top s, r => r.top.get s
  | .ak s, r => r.ak.get s
  | .sideAk t, r => ((Suit.all.filter (· != t)).map r.ak.get).sum

theorem Placed.read_of (m : Placed) (p : Placement) : m.read (Honours.of p) = m.count p := by
  have : ∀ f : Suit → Nat, (BySuit.ofFn f).get = f := fun f => funext (BySuit.get_ofFn f)
  cases m <;> simp [read, count, Honours.of, BySuit.map, Function.comp_def, this]

/-- The honours of class `c`'s placements, each once. -/
def honours (c : HandClass) : List Honours := ((placements c).map Honours.of).eraseDups

theorem mem_honours {c : HandClass} {r : Honours} :
    r ∈ honours c ↔ ∃ p ∈ placements c, Honours.of p = r := by
  simp [honours, List.mem_eraseDups]

/-- Each class's honours, by its index, worked out the first time they are
asked. -/
def honoursTable : Array (Thunk (List Honours)) := HandClass.all.map fun c => Thunk.mk fun _ => honours c

/-- The honours of the class at index `i`; none past the universe. -/
def honoursOf (i : Nat) : List Honours := ((honoursTable[i]?).map Thunk.get).getD []

theorem honoursOf_eq {i : Nat} {c : HandClass} (h : HandClass.all[i]? = some c) :
    honoursOf i = honours c := by
  simp [honoursOf, honoursTable, h, thunk_get]

namespace Term

/-- Does a hand of class `c` with honours `r` meet the term? -/
def holdsWith (t : Term) (c : HandClass) (r : Honours) : Bool :=
  t.holds c && t.placed.all fun (m, rg) => rg.contains (m.read r)

theorem holdsWith_of (t : Term) (c : HandClass) (p : Placement) :
    t.holdsWith c (Honours.of p) = t.holdsAt c p := by
  simp [holdsWith, holdsAt, Placed.read_of]

end Term

namespace Constraint

/-- Does a hand of class `c` with honours `r` meet the constraint? -/
def holdsWith (k : Constraint) (c : HandClass) (r : Honours) : Bool := k.terms.any (·.holdsWith c r)

theorem holdsWith_of (k : Constraint) (c : HandClass) (p : Placement) :
    k.holdsWith c (Honours.of p) = k.holdsAt c p := by
  simp [holdsWith, holdsAt, Term.holdsWith_of]

end Constraint

end Bid
