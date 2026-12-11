import Bid.Core.Rule

/-!
# Dispatch

In: a system. Out: its situations at a state, each clause of their guards
evaluated at most once: `System.tiersIn`, equal to `System.tiers`
(`tiersIn_eq`).

A guard is its clauses, joined with `,`, and holds when they all do. The
clauses of every situation's guard are kept once each (`Dispatch.clauses`),
and each situation's guard as the positions of its clauses there. At a state,
each clause's value is worked out the first time a guard needs it and kept for
the others.
-/

namespace Bid

/-- The clauses `g` joins with `,`. -/
def Guard.clauses : Guard → List Guard
  | .yes => []
  | .and g h => g.clauses ++ h.clauses
  | g => [g]

/-- A guard holds when each of its clauses does. -/
theorem Guard.eval_eq_all_clauses (s : State) (g : Guard) : g.eval s = g.clauses.all (·.eval s) := by
  induction g with
  | yes => rfl
  | and g h ihg ihh => simp only [eval, clauses, List.all_append, ihg, ihh]
  | _ => simp [clauses]

/-- The clauses of a system's situations, each once, and each situation with
the positions of its guard's clauses among them. -/
structure Dispatch where
  clauses : List Guard
  situations : List (Situation × List Nat)

/-- The dispatch of `xs`, in their order. -/
def Dispatch.of (xs : List Situation) : Dispatch :=
  let clauses := (xs.flatMap (·.guard.clauses)).eraseDups
  { clauses, situations := xs.map fun x => (x, x.guard.clauses.map clauses.idxOf) }

/-- Each clause's value at `s`, worked out when first read. -/
def Dispatch.at (d : Dispatch) (s : State) : Array (Thunk Bool) :=
  (d.clauses.map fun c => Thunk.mk fun _ => c.eval s).toArray

/-- Does the clause at position `i` hold, by the values `held`? -/
def held (values : Array (Thunk Bool)) (i : Nat) : Bool := (values[i]?.map Thunk.get).getD false

theorem held_idxOf (s : State) (cs : List Guard) {c : Guard} (h : c ∈ cs) :
    held ((cs.map fun c => Thunk.mk fun _ => c.eval s).toArray) (cs.idxOf c) = c.eval s := by
  have hi : cs.idxOf c < cs.length := List.idxOf_lt_length_of_mem h
  simp [held, hi, List.getElem_idxOf hi, Thunk.get]

namespace System

/-- `mostSpecific`, by the dispatch `d` of the situations. -/
def mostSpecificIn (d : Dispatch) (values : Array (Thunk Bool)) (fallback : Bool) : Option Situation :=
  (d.situations.find? fun (x, is) => x.fallback == fallback && is.all (held values)).map (·.1)

theorem mostSpecificIn_eq (sys : System) (s : State) (fallback : Bool) :
    mostSpecificIn (Dispatch.of sys.situations) ((Dispatch.of sys.situations).at s) fallback =
      sys.mostSpecific s fallback := by
  unfold mostSpecificIn mostSpecific Dispatch.of Dispatch.at
  simp only
  generalize hcs : (sys.situations.flatMap (·.guard.clauses)).eraseDups = cs
  have mem : ∀ x ∈ sys.situations, ∀ c ∈ x.guard.clauses, c ∈ cs := by
    intro x hx c hc
    rw [← hcs, List.mem_eraseDups]
    exact List.mem_flatMap.mpr ⟨x, hx, hc⟩
  rw [List.find?_map]
  have : ∀ x ∈ sys.situations,
      ((fun (p : Situation × List Nat) => p.1.fallback == fallback && p.2.all (held ((cs.map fun c => Thunk.mk fun _ => c.eval s).toArray))) ∘
        fun x => (x, x.guard.clauses.map cs.idxOf)) x = (x.fallback == fallback && x.guard.eval s) := by
    intro x hx
    simp only [Function.comp_apply, List.all_map, Guard.eval_eq_all_clauses s x.guard]
    congr 1
    apply all_congr_mem
    intro c hc
    exact held_idxOf s cs (mem x hx c hc)
  rw [find?_congr_mem this, Option.map_map]
  cases sys.situations.find? _ <;> rfl

/-- `tiers`, by the dispatch `d` of the situations. -/
def tiersIn (sys : System) (d : Dispatch) (s : State) : List Situation :=
  let values := d.at s
  sys.tiersBy s (mostSpecificIn d values)

theorem tiersIn_eq (sys : System) (s : State) :
    sys.tiersIn (Dispatch.of sys.situations) s = sys.tiers s := by
  simp only [tiersIn, tiers]
  congr 1
  funext fallback
  exact mostSpecificIn_eq sys s fallback

end System

end Bid
