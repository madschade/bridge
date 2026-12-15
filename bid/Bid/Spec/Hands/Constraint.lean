import Bid.Spec.Hands.Metric
import Bid.Spec.Hands.Placement

/-!
Constraints: the hands a rule needs, as an OR of terms, each an AND of bounds
on metrics and comparisons of suits. `hcp 15-17, balanced` is one term;
`hcp 13-21 | hcp 11-12, r20 20+` is two.

`holds` says whether a hand class meets one. `conjoin` and `disjoin` are AND and
OR, proved to mean that.
-/

namespace Bid

/-- A closed interval with optional ends; `none` is unbounded. Ends are integers
so that a partnership total moved by partner's part can fall below zero. -/
structure Range where
  min : Option Int := none
  max : Option Int := none
  deriving DecidableEq, Repr, Hashable

namespace Range

def contains (r : Range) (v : Nat) : Bool :=
  r.min.all (· ≤ (v : Int)) && r.max.all ((v : Int) ≤ ·)

private def maxOpt : Option Int → Option Int → Option Int
  | none, b => b
  | a, none => a
  | some a, some b => some (Max.max a b)

private def minOpt : Option Int → Option Int → Option Int
  | none, b => b
  | a, none => a
  | some a, some b => some (Min.min a b)

/-- The values in both. -/
def meet (r s : Range) : Range := ⟨maxOpt r.min s.min, minOpt r.max s.max⟩

theorem contains_meet (r s : Range) (v : Nat) :
    (r.meet s).contains v = (r.contains v && s.contains v) := by
  obtain ⟨a, b⟩ := r
  obtain ⟨c, d⟩ := s
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [meet, maxOpt, minOpt, contains, Option.all_none, Option.all_some, Bool.true_and, Bool.and_true] <;>
    all_goals (rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)

end Range

structure Bound where
  metric : Metric
  range : Range
  deriving DecidableEq, Repr, Hashable

def Bound.holds (b : Bound) (c : HandClass) : Bool := b.range.contains (b.metric.measure c)

/-- `longer` has more cards than `shorter`, or as many when `orEqual`. -/
structure Longer where
  longer : Suit
  shorter : Suit
  orEqual : Bool := false
  deriving DecidableEq, Repr, Hashable

def Longer.holds (l : Longer) (c : HandClass) : Bool :=
  if l.orEqual then c.length l.longer ≥ c.length l.shorter
  else c.length l.longer > c.length l.shorter

/-- An AND of bounds on metrics, comparisons of suits, bounds on where the
honours are, and notes. A hand class alone cannot meet the bounds on honours;
`holds` leaves them out, and `holdsAt` reads them off a placement. A note is
text for people: every hand holds it. -/
structure Term where
  bounds : List Bound := []
  longer : List Longer := []
  placed : List (Placed × Range) := []
  notes : List String := []
  deriving DecidableEq, Repr, Hashable

namespace Term

def holds (t : Term) (c : HandClass) : Bool :=
  t.bounds.all (·.holds c) && t.longer.all (·.holds c)

def conjoin (a b : Term) : Term :=
  ⟨a.bounds ++ b.bounds, a.longer ++ b.longer, a.placed ++ b.placed, a.notes ++ b.notes⟩

theorem holds_conjoin (a b : Term) (c : HandClass) :
    (a.conjoin b).holds c = (a.holds c && b.holds c) := by
  simp only [holds, conjoin, List.all_append]
  cases a.bounds.all (·.holds c) <;> cases b.bounds.all (·.holds c) <;> simp

/-- Does a hand of class `c` with its honours at `p` meet the term? -/
def holdsAt (t : Term) (c : HandClass) (p : Placement) : Bool :=
  t.holds c && t.placed.all fun (m, r) => r.contains (m.count p)

theorem holdsAt_conjoin (a b : Term) (c : HandClass) (p : Placement) :
    (a.conjoin b).holdsAt c p = (a.holdsAt c p && b.holdsAt c p) := by
  unfold holdsAt
  rw [holds_conjoin]
  simp only [conjoin, List.all_append]
  generalize a.holds c = w
  generalize b.holds c = x
  generalize a.placed.all _ = y
  generalize b.placed.all _ = z
  cases w <;> cases x <;> cases y <;> cases z <;> rfl

/-- A term with no bound on where honours are is met alike at every placement. -/
theorem holdsAt_of_placed_nil {t : Term} (h : t.placed = []) (c : HandClass) (p : Placement) :
    t.holdsAt c p = t.holds c := by
  simp [holdsAt, h]

end Term

structure Constraint where
  terms : List Term
  deriving DecidableEq, Repr, Hashable, Inhabited

namespace Constraint

def holds (k : Constraint) (c : HandClass) : Bool := k.terms.any (·.holds c)

/-- Every hand. -/
def any : Constraint := ⟨[{}]⟩

/-- No hand. -/
def never : Constraint := ⟨[]⟩

def ofTerm (t : Term) : Constraint := ⟨[t]⟩

def conjoin (a b : Constraint) : Constraint :=
  ⟨a.terms.flatMap fun x => b.terms.map x.conjoin⟩

def disjoin (a b : Constraint) : Constraint := ⟨a.terms ++ b.terms⟩

@[simp] theorem holds_any (c : HandClass) : any.holds c = true := by
  simp [any, holds, Term.holds]

@[simp] theorem holds_never (c : HandClass) : never.holds c = false := by
  simp [never, holds]

/-- Does a hand of class `c` with its honours at `p` meet the constraint? -/
def holdsAt (k : Constraint) (c : HandClass) (p : Placement) : Bool := k.terms.any (·.holdsAt c p)

/-- Does some term bound where honours are? -/
def hasPlaced (k : Constraint) : Bool := k.terms.any (!·.placed.isEmpty)

theorem holdsAt_disjoin (a b : Constraint) (c : HandClass) (p : Placement) :
    (a.disjoin b).holdsAt c p = (a.holdsAt c p || b.holdsAt c p) := by
  simp [disjoin, holdsAt, List.any_append]

theorem holdsAt_conjoin (a b : Constraint) (c : HandClass) (p : Placement) :
    (a.conjoin b).holdsAt c p = (a.holdsAt c p && b.holdsAt c p) := by
  obtain ⟨xs⟩ := a
  obtain ⟨ys⟩ := b
  simp only [conjoin, holdsAt]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.any_append, List.any_cons, List.any_map] at *
    rw [ih]
    have : (ys.any fun y => (x.conjoin y).holdsAt c p) = (x.holdsAt c p && ys.any (·.holdsAt c p)) := by
      simp only [Term.holdsAt_conjoin]
      cases x.holdsAt c p <;> simp
    simp only [Function.comp_def] at this ⊢
    rw [this]
    cases x.holdsAt c p <;> cases ys.any (·.holdsAt c p) <;> simp

/-- With no bound on where honours are, a constraint is met alike at every
placement. -/
theorem holdsAt_of_hasPlaced {k : Constraint} (h : k.hasPlaced = false) (c : HandClass)
    (p : Placement) : k.holdsAt c p = k.holds c := by
  obtain ⟨ts⟩ := k
  have none : ∀ t ∈ ts, t.placed = [] := by
    intro t ht
    have := List.any_eq_false.mp h t ht
    simpa using this
  simp only [holdsAt, holds]
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.any_cons]
    rw [Term.holdsAt_of_placed_nil (none t (by simp)),
      ih (by simp_all [hasPlaced]) (fun x hx => none x (by simp [hx]))]

theorem holds_disjoin (a b : Constraint) (c : HandClass) :
    (a.disjoin b).holds c = (a.holds c || b.holds c) := by
  simp [disjoin, holds, List.any_append]

theorem holds_conjoin (a b : Constraint) (c : HandClass) :
    (a.conjoin b).holds c = (a.holds c && b.holds c) := by
  obtain ⟨xs⟩ := a
  obtain ⟨ys⟩ := b
  simp only [conjoin, holds]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.any_append, List.any_cons, List.any_map] at *
    rw [ih]
    have : (ys.any fun y => (x.conjoin y).holds c) = (x.holds c && ys.any (·.holds c)) := by
      simp only [Term.holds_conjoin]
      cases x.holds c <;> simp
    simp only [Function.comp_def] at this ⊢
    rw [this]
    cases x.holds c <;> cases ys.any (·.holds c) <;> simp

end Constraint

end Bid
