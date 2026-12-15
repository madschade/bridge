import Bid.Spec.Language.State
import Bid.Hands.BoundsLemmas

/-!
`State.range` at speed: `State.fastRange` reads the least and greatest values
off `Mask.spread`, and is proved to be `State.range`, so compiled code runs it
in its place (`@[csimp]`).
-/

namespace Bid

open Mask

namespace State

/-- `range`, read off `Mask.spread`. -/
def fastRange (s : State) (seat : Seat) : Option Nat := do
  let shown := (s.facts seat).shown
  let (lo, hi) ← Mask.spread shown .hcp
  let width := hi - lo
  match (s.sideFacts seat.side).fit with
  | none => pure width
  | some t =>
    let (slo, shi) ← Mask.spread shown (.supportPoints t)
    pure (Min.min width (shi - slo))

end State

theorem mem_valuesIn {metric : Metric} {m v : Nat} :
    v ∈ valuesIn metric m ↔ ∃ i c, m.testBit i = true ∧ HandClass.all[i]? = some c ∧ metric.measure c = v := by
  simp only [valuesIn, List.mem_map, mem_classesIn]
  constructor
  · rintro ⟨i, ⟨hi, hb⟩, rfl⟩
    exact ⟨i, HandClass.all[i], hb, by simp [hi], by simp [getElem!_pos HandClass.all i hi]⟩
  · rintro ⟨i, c, hb, hc, rfl⟩
    have hi := (Array.getElem?_eq_some_iff.mp hc).1
    refine ⟨i, ⟨hi, hb⟩, ?_⟩
    rw [getElem!_pos HandClass.all i hi]
    exact congrArg _ (Option.some.inj ((Array.getElem?_eq_getElem hi).symm.trans hc))

/-- `Mask.spread` is none exactly where the mask has no class. -/
theorem valuesIn_nil_of_spread {m : Nat} {metric metric' : Metric} (h : spread m metric = none) :
    valuesIn metric' m = [] := by
  rw [spread_eq_none] at h
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v hv
  obtain ⟨i, c, hb, hc, -⟩ := mem_valuesIn.mp hv
  have hi := (Array.getElem?_eq_some_iff.mp hc).1
  have := congrArg (·.testBit i) h
  simp only [Nat.testBit_and, testBit_full, Nat.zero_testBit, hb, Bool.true_and, decide_eq_false_iff_not] at this
  exact this hi

/-- `Mask.spread` is the least and greatest of the classes in the mask. -/
theorem spread_eq (m : Nat) (metric : Metric) :
    spread m metric = (do pure ((← (valuesIn metric m).min?), (← (valuesIn metric m).max?))) := by
  cases h : spread m metric with
  | none => simp [valuesIn_nil_of_spread (metric' := metric) h]
  | some p =>
    obtain ⟨lo, hi⟩ := p
    obtain ⟨hall, ⟨i, c, hb, hc, hlo⟩, ⟨j, d, hb', hd, hhi⟩⟩ := spread_spec m metric lo hi h
    have hmin : (valuesIn metric m).min? = some lo := List.min?_eq_some_iff.mpr
      ⟨mem_valuesIn.mpr ⟨i, c, hb, hc, hlo⟩, fun b hb => by
        obtain ⟨k, e, hk, he, rfl⟩ := mem_valuesIn.mp hb; exact (hall k e hk he).1⟩
    have hmax : (valuesIn metric m).max? = some hi := List.max?_eq_some_iff.mpr
      ⟨mem_valuesIn.mpr ⟨j, d, hb', hd, hhi⟩, fun b hb => by
        obtain ⟨k, e, hk, he, rfl⟩ := mem_valuesIn.mp hb; exact (hall k e hk he).2⟩
    simp [hmin, hmax]

theorem fastRange_eq (s : State) (seat : Seat) : s.fastRange seat = s.range seat := by
  unfold State.fastRange State.range
  dsimp only
  simp only [spread_eq]
  cases valuesIn .hcp (s.facts seat).shown with
  | nil => rfl
  | cons a l =>
    simp only [List.min?_cons, List.max?_cons, Option.pure_def]
    cases (s.sideFacts seat.side).fit with
    | none => rfl
    | some t =>
      cases h : valuesIn (.supportPoints t) (s.facts seat).shown <;> simp [h, List.min?_cons, List.max?_cons]

@[csimp] theorem range_eq_fastRange : @State.range = @State.fastRange := by
  funext s seat
  exact (fastRange_eq s seat).symm

end Bid
