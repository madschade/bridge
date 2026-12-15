import Bid.Hands.Bounds

/-!
`Mask.counts` and `Mask.bounds` proved against the classes in a mask
(`Mask.classesIn`).

- `counts_eq`: `counts` gives, for each value below its bound, how many classes
  in the mask have it.
- `Spread.ofCounts_spec`: from counts of some values, `ofCounts` gives their
  least, their greatest and their median (`Spread.Of`), none for none.
- `bounds_eq_none`: `bounds` is none exactly for a mask with no class.
- `bounds_hcp`, `bounds_sp`: its HCP, and its support points with each suit as
  trump, are the spread of the classes' values (`valuesIn`).
- `bounds_minLength`: its fewest cards in each suit are the classes' fewest.
- `bounds_qjFloors`: its floors are, for each count of aces and kings some class
  holds, the fewest HCP in queens and jacks among those classes (`qjFloorsOf`).

`classes_fit`, that every class's values fit `bounds`' tallies, is checked with
`native_decide`, which trusts Lean's compiled code.
-/

namespace Bid
/-- `s` is the spread of the values `vs`: their least, their greatest, and the
first value at which at least half of them have been counted. -/
def Spread.Of (vs : List Nat) (s : Spread) : Prop :=
  vs.min? = some s.lo ∧ vs.max? = some s.hi ∧ 2 * (vs.filter (· ≤ s.mid)).length ≥ vs.length ∧
    ∀ v < s.mid, 2 * (vs.filter (· ≤ v)).length < vs.length

namespace Spread

/-- How many of `c` count values below `n`. -/
def below (c : Array Nat) (n : Nat) : Nat := ((List.range n).map (c[·]!)).sum

theorem below_succ (c : Array Nat) (n : Nat) : below c (n + 1) = below c n + c[n]! := by
  simp [below, List.range_succ]

/-- The step of `ofCounts`' search for the median. -/
def midStep (c : Array Nat) (total : Nat) (acc : Option Nat × Nat) (v : Nat) : Option Nat × Nat :=
  match acc with
  | (some m, seen) => (some m, seen)
  | (none, seen) =>
    let seen := seen + c[v]!
    if 2 * seen ≥ total then (some v, seen) else (none, seen)

theorem midStep_fold (c : Array Nat) (total n : Nat) :
    ((List.range n).foldl (midStep c total) (none, 0)).1 = (List.range n).find? (fun v => 2 * below c (v + 1) ≥ total) ∧
    ((List.range n).find? (fun v => 2 * below c (v + 1) ≥ total) = none →
      ((List.range n).foldl (midStep c total) (none, 0)).2 = below c n) := by
  induction n with
  | zero => simp [below]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [List.range_succ, List.foldl_append, List.find?_append]
    generalize hst : (List.range n).foldl (midStep c total) (none, 0) = st at h1 h2
    rcases st with ⟨o, seen⟩
    simp only at h1
    cases hf : (List.range n).find? (fun v => 2 * below c (v + 1) ≥ total) with
    | some v =>
      rw [hf] at h1; subst h1
      simp [midStep]
    | none =>
      rw [hf] at h1; subst h1
      have hs : seen = below c n := h2 hf
      subst hs
      simp only [List.foldl_cons, List.foldl_nil, midStep, Option.none_or, List.find?_cons, List.find?_nil]
      rw [below_succ]
      by_cases hp : 2 * (below c n + c[n]!) ≥ total <;> simp [hp]

theorem foldl_ext' {α β : Type} (f g : α → β → α) (h : ∀ a b, f a b = g a b) (l : List β) (init : α) :
    l.foldl f init = l.foldl g init := by
  rw [show f = g from funext fun a => funext fun b => h a b]

/-- The greatest of `0 … n-1` that `p` holds of, found from the top. -/
theorem find?_reverse_range {n hi : Nat} {p : Nat → Bool} (h : (List.range n).reverse.find? p = some hi) :
    p hi ∧ hi < n ∧ ∀ j, hi < j → j < n → p j = false := by
  rw [List.find?_eq_some_iff_getElem] at h
  obtain ⟨hp, i, hi', he, hj⟩ := h
  simp only [List.length_reverse, List.length_range] at hi'
  simp only [List.getElem_reverse, List.getElem_range, List.length_range] at he
  refine ⟨hp, by omega, fun j h1 h2 => ?_⟩
  have := hj (n - 1 - j) (by omega)
  simp only [List.getElem_reverse, List.getElem_range, List.length_range] at this
  simpa [show n - 1 - (n - 1 - j) = j by omega] using this

theorem filter_lt_succ (vs : List Nat) (n : Nat) :
    (vs.filter (· < n + 1)).length = (vs.filter (· < n)).length + vs.count n := by
  induction vs with
  | nil => simp
  | cons x vs ih =>
    simp only [List.filter_cons, List.count_cons]
    by_cases h1 : x < n
    · simp [h1, show x < n + 1 by omega, show x ≠ n by omega, ih]; omega
    · by_cases h2 : x = n
      · subst h2; simp [ih]; omega
      · simp [h1, show ¬ x < n + 1 by omega, h2, ih]

theorem below_eq (c : Array Nat) (vs : List Nat) (hc : ∀ v < c.size, c[v]! = vs.count v) :
    ∀ n ≤ c.size, below c n = (vs.filter (· < n)).length := by
  intro n hn
  induction n with
  | zero =>
    simp only [below, List.range_zero, List.map_nil, List.sum_nil]
    rw [List.filter_eq_nil_iff.mpr (by simp)]; rfl
  | succ n ih => rw [below_succ, ih (by omega), hc n (by omega), filter_lt_succ]

theorem toList_sum (c : Array Nat) : c.toList.sum = below c c.size := by
  unfold below
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h _; simp only [List.getElem_map, List.getElem_range, Array.getElem_toList]
    exact (getElem!_pos c i (by simpa using h)).symm

theorem filter_lt_size {vs : List Nat} {n : Nat} (h : ∀ x ∈ vs, x < n) : (vs.filter (· < n)).length = vs.length := by
  rw [List.filter_eq_self.mpr (by simpa using h)]

theorem filter_le_lt (vs : List Nat) (v : Nat) : vs.filter (· ≤ v) = vs.filter (· < v + 1) := by
  congr 1

/-- What `ofCounts` gives for counts `c` of the values `vs`, each below its
size: none for none; else their least, their greatest, and the first value at
which at least half of them have been counted. -/
theorem ofCounts_spec (c : Array Nat) (vs : List Nat) (hc : ∀ v < c.size, c[v]! = vs.count v)
    (hvs : ∀ x ∈ vs, x < c.size) :
    (ofCounts c = none ↔ vs = []) ∧ ∀ s, ofCounts c = some s → Spread.Of vs s := by
  have hpos : ∀ v, v < c.size → (c[v]! > 0 ↔ v ∈ vs) := by
    intro v hv; rw [hc v hv]; simp [List.count_pos_iff]
  have hmid := midStep_fold c c.toList.sum c.size
  rw [toList_sum, below_eq c vs hc _ (Nat.le_refl _), filter_lt_size hvs] at hmid
  have hP : ∀ v, v < c.size → ((2 * below c (v + 1) ≥ vs.length) ↔ 2 * (vs.filter (· ≤ v)).length ≥ vs.length) := by
    intro v hv; rw [below_eq c vs hc _ (by omega), filter_le_lt]
  unfold ofCounts
  simp only [List.head?_filter, List.getLast?_filter]
  rw [foldl_ext' _ (midStep c c.toList.sum) (by intro a b; rcases a with ⟨_ | _, _⟩ <;> rfl)]
  have hall : (vs.filter (· ≤ c.size - 1)).length = vs.length := by
    rw [List.filter_eq_self.mpr (by intro x hx; have := hvs x hx; simp; omega)]
  cases hlo : (List.range c.size).find? (fun v => decide (c[v]! > 0)) with
  | none =>
    rw [List.find?_range_eq_none] at hlo
    have hvs0 : vs = [] := by
      cases vs with
      | nil => rfl
      | cons x vs =>
        have hx := hvs x (List.mem_cons_self ..)
        have := hlo x hx
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
        exact absurd ((hpos x hx).mpr (List.mem_cons_self ..)) this
    simp [hvs0]
  | some lo =>
    rw [List.find?_range_eq_some] at hlo
    obtain ⟨hplo, hlo_lt, hbelow⟩ := hlo
    simp only [decide_eq_true_eq, List.mem_range] at hplo hlo_lt
    have hlo_vs : lo ∈ vs := (hpos lo hlo_lt).mp hplo
    cases hhi : (List.range c.size).reverse.find? (fun v => decide (c[v]! > 0)) with
    | none =>
      rw [List.find?_eq_none] at hhi
      exact absurd (by simpa using hplo) (hhi lo (by simpa using hlo_lt))
    | some hi =>
      obtain ⟨hphi, hhi_lt, habove⟩ := find?_reverse_range hhi
      simp only [decide_eq_true_eq] at hphi
      have hne : vs ≠ [] := List.ne_nil_of_mem hlo_vs
      cases hm : (List.range c.size).find? (fun v => 2 * below c (v + 1) ≥ vs.length) with
      | none =>
        rw [List.find?_range_eq_none] at hm
        have := hm (c.size - 1) (by omega)
        rw [show c.size - 1 + 1 = c.size by omega, below_eq c vs hc _ (Nat.le_refl _), filter_lt_size hvs] at this
        simp at this; omega
      | some mid =>
        have htot : c.toList.sum = vs.length := by
          rw [toList_sum, below_eq c vs hc _ (Nat.le_refl _), filter_lt_size hvs]
        rw [htot, hmid.1, hm]
        refine ⟨by simpa using hne, fun s hs => ?_⟩
        unfold Spread.Of
        simp only [Option.some.injEq] at hs
        subst hs
        simp only [Option.getD_some]
        rw [List.find?_range_eq_some] at hm
        obtain ⟨hpm, hmlt, hmb⟩ := hm
        simp only [decide_eq_true_eq, List.mem_range] at hpm hmlt
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [List.min?_eq_some_iff]
          refine ⟨hlo_vs, fun b hb => ?_⟩
          apply Nat.le_of_not_lt; intro hlt
          have := hbelow b hlt
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
          exact this ((hpos b (by omega)).mpr hb)
        · rw [List.max?_eq_some_iff]
          refine ⟨(hpos hi hhi_lt).mp hphi, fun b hb => ?_⟩
          apply Nat.le_of_not_lt; intro hlt
          have := habove b hlt (hvs b hb)
          rw [show (decide (c[b]! > 0)) = true by simpa using (hpos b (hvs b hb)).mpr hb] at this; cases this
        · exact (hP mid hmlt).mp hpm
        · intro v hv
          have := hmb v hv
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
          have := mt (hP v (by omega)).mpr this
          omega

end Spread
namespace Mask

/-- One more of value `v`, where `a` counts it. -/
def bump (a : Array Nat) (v : Nat) : Array Nat := if v < a.size then a.modify v (· + 1) else a

/-- The least of `o` and `v`. -/
def low (o : Option Nat) (v : Nat) : Option Nat := some ((o.map (Min.min · v)).getD v)

theorem size_bump (a : Array Nat) (v : Nat) : (bump a v).size = a.size := by
  unfold bump; split <;> simp

theorem bump_fold (f : Nat → Nat) (l : List Nat) (acc : Array Nat) (v : Nat) :
    (l.foldl (fun a i => bump a (f i)) acc)[v]? = acc[v]?.map (· + (l.filter (f · == v)).length) := by
  induction l generalizing acc with
  | nil => simp only [List.foldl_nil, List.filter_nil, List.length_nil, Nat.add_zero]; cases acc[v]? <;> rfl
  | cons i l ih =>
    rw [List.foldl_cons, ih, List.filter_cons]
    unfold bump
    by_cases e : f i = v
    · subst e
      by_cases hw : f i < acc.size
      · simp only [hw, ↓reduceIte, Array.getElem?_modify, beq_self_eq_true, List.length_cons]
        cases acc[f i]? <;> simp; omega
      · simp only [hw, ↓reduceIte, beq_self_eq_true, List.length_cons]
        rw [Array.getElem?_eq_none (by omega)]; rfl
    · have : (f i == v) = false := by simp [e]
      split <;> simp only [Array.getElem?_modify, e, ↓reduceIte, this, Bool.false_eq_true] <;> rfl

theorem low_fold (f : Nat → Nat) (l : List Nat) (o : Option Nat) :
    l.foldl (fun o i => low o (f i)) o = (o.toList ++ l.map f).min? := by
  induction l generalizing o with
  | nil => cases o <;> simp
  | cons i l ih =>
    rw [List.foldl_cons, ih]
    cases o with
    | none => simp [low]
    | some a =>
      simp only [low, Option.map_some, Option.getD_some, Option.toList_some, List.map_cons, List.cons_append,
        List.nil_append, List.min?_cons']
      rw [List.foldl_cons]

/-- The value of `metric` for class `i`. -/
def valueAt (metric : Metric) (i : Nat) : Nat := (valuesOf metric).getD i 0

/-- The support points of class `i` with the `k`th suit as trump. -/
def spAt (k i : Nat) : Nat := ((Suit.all.toArray.map fun t => valuesOf (.supportPoints t)).getD k #[]).getD i 0

/-- The length of the `k`th suit of class `i`. -/
def lengthAt (k i : Nat) : Nat := ((Suit.all.toArray.map fun t => valuesOf (.length t)).getD k #[]).getD i 0

/-- Where `bounds` files class `i`'s queens and jacks: by its aces and kings. -/
def qjIndex (i : Nat) : Nat := valueAt .aces i * (perRank + 1) + valueAt .kings i

/-- `bounds`' pass over one class. -/
def tallyStep (t : Tally) (i : Nat) : Tally :=
  { hcp := bump t.hcp (valueAt .hcp i)
    sp := Nat.fold Suit.all.length (init := t.sp) fun k _ sp => sp.modify k fun a => bump a (spAt k i)
    minLength := Nat.fold Suit.all.length (init := t.minLength) fun k _ ls => ls.modify k fun o => low o (lengthAt k i)
    qj := t.qj.modify (qjIndex i) fun o => low o (valueAt .queensJacks i) }

/-- What `bounds`' pass starts from. -/
def tallyStart : Tally :=
  ⟨Array.replicate (Strength.deckHcp + 1) 0, Array.replicate Suit.all.length (Array.replicate spValues 0),
    Array.replicate Suit.all.length none, Array.replicate ((perRank + 1) * (perRank + 1)) none⟩

/-- What `bounds` makes of its pass. -/
def boundsOf (t : Tally) : Option Bounds := do
  let counts := perRank + 1
  let hcp ← Spread.ofCounts t.hcp
  let sp (s : Suit) := (Spread.ofCounts (t.sp.getD s.order #[])).getD ⟨0, 0, 0⟩
  let minLength (s : Suit) := (t.minLength.getD s.order none).getD 0
  let floors := (List.range counts).flatMap fun a => (List.range counts).filterMap fun k =>
    (t.qj.getD (a * counts + k) none).map fun qj => ⟨a, k, qj⟩
  pure ⟨hcp, BySuit.ofFn minLength, BySuit.ofFn sp, floors⟩

theorem bounds_eq (m : Nat) : bounds m = boundsOf ((classesIn m).foldl tallyStep tallyStart) := by
  have : (members m HandClass.all.size).toList = classesIn m := by simp [members, classesIn]
  rw [← this, Array.foldl_toList]
  rfl

theorem fold_modify {β : Type} (n : Nat) (g : Nat → β → β) (a : Array β) (j : Nat) :
    (Nat.fold n (fun k _ a => a.modify k (g k)) a)[j]? = if j < n then a[j]?.map (g j) else a[j]? := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.fold_succ, Array.getElem?_modify, ih]
    by_cases e : n = j
    · subst e; simp
    · simp only [e, ↓reduceIte]
      by_cases h : j < n
      · simp [h, show j < n + 1 by omega]
      · simp [h, show ¬ j < n + 1 by omega]

theorem foldl_map_option {β : Type} (g : Nat → β → β) (l : List Nat) (o : Option β) :
    l.foldl (fun o i => o.map (g i)) o = o.map fun a => l.foldl (fun a i => g i a) a := by
  induction l generalizing o with
  | nil => cases o <;> rfl
  | cons i l ih => rw [List.foldl_cons, ih]; cases o <;> rfl

theorem tally_hcp (l : List Nat) (t : Tally) :
    (l.foldl tallyStep t).hcp = l.foldl (fun a i => bump a (valueAt .hcp i)) t.hcp :=
  (List.foldl_hom Tally.hcp (fun _ _ => rfl)).symm

theorem tally_sp (l : List Nat) (t : Tally) {k : Nat} (hk : k < Suit.all.length) :
    (l.foldl tallyStep t).sp[k]? = t.sp[k]?.map fun a => l.foldl (fun a i => bump a (spAt k i)) a := by
  rw [← foldl_map_option (fun i a => bump a (spAt k i))]
  refine (List.foldl_hom (fun t : Tally => t.sp[k]?) (fun x y => ?_)).symm
  simp only [tallyStep]
  rw [fold_modify]; simp [hk]

theorem tally_minLength (l : List Nat) (t : Tally) {k : Nat} (hk : k < Suit.all.length) :
    (l.foldl tallyStep t).minLength[k]? = t.minLength[k]?.map fun o => l.foldl (fun o i => low o (lengthAt k i)) o := by
  rw [← foldl_map_option (fun i o => low o (lengthAt k i))]
  refine (List.foldl_hom (fun t : Tally => t.minLength[k]?) (fun x y => ?_)).symm
  simp only [tallyStep]
  rw [fold_modify]; simp [hk]

theorem tally_qj (l : List Nat) (t : Tally) (j : Nat) :
    (l.foldl tallyStep t).qj[j]? =
      t.qj[j]?.map fun o => (l.filter (qjIndex · == j)).foldl (fun o i => low o (valueAt .queensJacks i)) o := by
  induction l generalizing t with
  | nil => simp only [List.foldl_nil, List.filter_nil]; cases t.qj[j]? <;> rfl
  | cons i l ih =>
    rw [List.foldl_cons, ih, List.filter_cons]
    simp only [tallyStep, Array.getElem?_modify]
    by_cases e : qjIndex i = j
    · subst e; cases t.qj[qjIndex i]? <;> simp
    · simp [e]

/-- Every class's values fit `bounds`' tallies. -/
theorem classes_fit : HandClass.all.all (fun c => c.hcp ≤ Strength.deckHcp && c.aces ≤ perRank &&
    c.kings ≤ perRank && Suit.all.all fun t => c.supportPoints t < spValues) = true := by native_decide

theorem mem_classesIn {m i : Nat} : i ∈ classesIn m ↔ i < HandClass.all.size ∧ m.testBit i = true := by
  simp [classesIn]

theorem valueAt_eq (metric : Metric) {i : Nat} (hi : i < HandClass.all.size) :
    valueAt metric i = metric.measure HandClass.all[i] := by
  rw [valueAt, valuesOf_eq]; simp [hi]

theorem fits {i : Nat} (hi : i < HandClass.all.size) :
    HandClass.all[i].hcp ≤ Strength.deckHcp ∧ HandClass.all[i].aces ≤ perRank ∧ HandClass.all[i].kings ≤ perRank ∧
      ∀ t, HandClass.all[i].supportPoints t < spValues := by
  have := Array.all_eq_true_iff_forall_mem.mp classes_fit _ (Array.getElem_mem hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at this
  exact ⟨this.1.1.1, this.1.1.2, this.1.2, fun t => by simpa using this.2 t (Suit.mem_all t)⟩

theorem filter_length_count (f : Nat → Nat) (l : List Nat) (v : Nat) :
    (l.filter (f · == v)).length = (l.map f).count v := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.filter_cons, List.map_cons, List.count_cons]; split <;> simp_all

theorem getElem!_of_getElem? {a : Array Nat} {v x : Nat} (h : a[v]? = some x) : a[v]! = x := by
  rw [getElem!_def, h]

theorem size_fold_bump (f : Nat → Nat) (l : List Nat) (a : Array Nat) :
    (l.foldl (fun a i => bump a (f i)) a).size = a.size := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih => rw [List.foldl_cons, ih, size_bump]

theorem counts_of (metric : Metric) (m : Nat) (f : Nat → Nat)
    (hf : ∀ i ∈ classesIn m, f i = metric.measure HandClass.all[i]!) (n : Nat)
    (hn : ∀ x ∈ valuesIn metric m, x < n) :
    let c := (classesIn m).foldl (fun a i => bump a (f i)) (Array.replicate n 0)
    (∀ v < c.size, c[v]! = (valuesIn metric m).count v) ∧ ∀ x ∈ valuesIn metric m, x < c.size := by
  intro c
  have hs : c.size = n := by simp [c, size_fold_bump]
  refine ⟨fun v hv => ?_, by rw [hs]; exact hn⟩
  rw [hs] at hv
  apply getElem!_of_getElem?
  simp only [c, bump_fold, Array.getElem?_replicate, hv, ↓reduceIte, Option.map_some, Nat.zero_add,
    filter_length_count, valuesIn]
  rw [List.map_congr_left hf]

theorem tally_eq_nil (m : Nat) : classesIn m = [] ↔ valuesIn .hcp m = [] := by
  simp [valuesIn]

/-- `bounds` is none exactly for a mask with no class in it. -/
theorem bounds_eq_none (m : Nat) : bounds m = none ↔ classesIn m = [] := by
  rw [bounds_eq, tally_eq_nil]
  have := counts_of .hcp m (valueAt .hcp) (fun i hi => by
    rw [valueAt_eq _ (mem_classesIn.mp hi).1, getElem!_pos HandClass.all i (mem_classesIn.mp hi).1])
    (Strength.deckHcp + 1) (fun x hx => by
      simp only [valuesIn, List.mem_map] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      have hi' := (mem_classesIn.mp hi).1
      have := (fits hi').1
      rw [getElem!_pos HandClass.all i hi', Metric.measure]
      generalize HandClass.all[i].hcp = h at this ⊢
      generalize Strength.deckHcp = d at this ⊢
      omega)
  rw [← (Spread.ofCounts_spec _ _ this.1 this.2).1,
    ← show tallyStart.hcp = Array.replicate (Strength.deckHcp + 1) 0 from rfl, ← tally_hcp]
  unfold boundsOf
  cases Spread.ofCounts ((classesIn m).foldl tallyStep tallyStart).hcp with
  | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | some _ => constructor <;> intro h <;> cases h

theorem boundsOf_some {T : Tally} {B : Bounds} (h : boundsOf T = some B) :
    Spread.ofCounts T.hcp = some B.hcp ∧
    (∀ s, B.sp.get s = (Spread.ofCounts (T.sp.getD s.order #[])).getD ⟨0, 0, 0⟩) ∧
    (∀ s, B.minLength.get s = (T.minLength.getD s.order none).getD 0) ∧
    B.qjFloors = (List.range (perRank + 1)).flatMap fun a => (List.range (perRank + 1)).filterMap fun k =>
      (T.qj.getD (a * (perRank + 1) + k) none).map fun qj => ⟨a, k, qj⟩ := by
  unfold boundsOf at h
  cases hc : Spread.ofCounts T.hcp with
  | none => rw [hc] at h; cases h
  | some x =>
    rw [hc] at h
    cases h
    refine ⟨rfl, fun s => ?_, fun s => ?_, rfl⟩ <;> cases s <;> rfl

theorem suit_getD {β : Type} (g : Suit → β) (d : β) (s : Suit) :
    (Suit.all.toArray.map g).getD s.order d = g s := by
  cases s <;> simp [Array.getD_eq_getD_getElem?, Suit.all, Suit.order]

theorem spAt_eq (s : Suit) {i : Nat} (hi : i < HandClass.all.size) :
    spAt s.order i = (Metric.supportPoints s).measure HandClass.all[i] := by
  have := valueAt_eq (.supportPoints s) hi
  unfold valueAt at this
  unfold spAt
  rw [suit_getD (fun t => valuesOf (.supportPoints t))]
  exact this

theorem lengthAt_eq (s : Suit) {i : Nat} (hi : i < HandClass.all.size) :
    lengthAt s.order i = (Metric.length s).measure HandClass.all[i] := by
  have := valueAt_eq (.length s) hi
  unfold valueAt at this
  unfold lengthAt
  rw [suit_getD (fun t => valuesOf (.length t))]
  exact this

theorem measure_of_mem {metric : Metric} {m i : Nat} (hi : i ∈ classesIn m) :
    metric.measure HandClass.all[i]! = metric.measure (HandClass.all[i]'((mem_classesIn.mp hi).1)) := by
  rw [getElem!_pos HandClass.all i (mem_classesIn.mp hi).1]

/-- The bounds' HCP are the spread of the HCP of the classes in the mask. -/
theorem bounds_hcp {m : Nat} {B : Bounds} (h : bounds m = some B) : Spread.Of (valuesIn .hcp m) B.hcp := by
  rw [bounds_eq] at h
  have hb := (boundsOf_some h).1
  rw [tally_hcp, show tallyStart.hcp = Array.replicate (Strength.deckHcp + 1) 0 from rfl] at hb
  have := counts_of .hcp m (valueAt .hcp) (fun i hi => by
    rw [valueAt_eq _ (mem_classesIn.mp hi).1, measure_of_mem hi])
    (Strength.deckHcp + 1) (fun x hx => by
      simp only [valuesIn, List.mem_map] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      have hi' := (mem_classesIn.mp hi).1
      have := (fits hi').1
      rw [getElem!_pos HandClass.all i hi', Metric.measure]
      generalize HandClass.all[i].hcp = h at this ⊢
      generalize Strength.deckHcp = d at this ⊢
      omega)
  exact (Spread.ofCounts_spec _ _ this.1 this.2).2 _ hb

/-- The bounds' support points with each suit as trump are the spread of those
of the classes in the mask. -/
theorem bounds_sp {m : Nat} {B : Bounds} (h : bounds m = some B) (s : Suit) :
    Spread.Of (valuesIn (.supportPoints s) m) (B.sp.get s) := by
  have hne : classesIn m ≠ [] := fun e => by rw [(bounds_eq_none m).mpr e] at h; cases h
  rw [bounds_eq] at h
  rw [(boundsOf_some h).2.1 s, Array.getD_eq_getD_getElem?,
    tally_sp _ _ (show s.order < Suit.all.length by cases s <;> decide),
    show tallyStart.sp[s.order]? = some (Array.replicate spValues 0) by cases s <;> rfl]
  rw [Option.map_some, Option.getD_some]
  have := counts_of (.supportPoints s) m (spAt s.order) (fun i hi => by
    rw [spAt_eq s (mem_classesIn.mp hi).1, measure_of_mem hi]) spValues (fun x hx => by
      simp only [valuesIn, List.mem_map] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      have hi' := (mem_classesIn.mp hi).1
      have := (fits hi').2.2.2 s
      rw [getElem!_pos HandClass.all i hi', Metric.measure]
      exact this)
  obtain ⟨h1, h2⟩ := Spread.ofCounts_spec _ _ this.1 this.2
  cases hc : Spread.ofCounts ((classesIn m).foldl (fun a i => bump a (spAt s.order i)) (Array.replicate spValues 0)) with
  | none =>
    have := h1.mp hc
    simp [valuesIn, hne] at this
  | some x => exact h2 x hc

theorem ne_nil_of_bounds {m : Nat} {B : Bounds} (h : bounds m = some B) : classesIn m ≠ [] :=
  fun e => by rw [(bounds_eq_none m).mpr e] at h; cases h

theorem valuesIn_ne_nil {m : Nat} (metric : Metric) (h : classesIn m ≠ []) : valuesIn metric m ≠ [] := by
  unfold valuesIn; intro e; exact h (List.map_eq_nil_iff.mp e)

/-- The bounds' fewest cards in each suit are the fewest of the classes in the
mask. -/
theorem bounds_minLength {m : Nat} {B : Bounds} (h : bounds m = some B) (s : Suit) :
    (valuesIn (.length s) m).min? = some (B.minLength.get s) := by
  have hne := valuesIn_ne_nil (.length s) (ne_nil_of_bounds h)
  rw [bounds_eq] at h
  rw [(boundsOf_some h).2.2.1 s, Array.getD_eq_getD_getElem?,
    tally_minLength _ _ (show s.order < Suit.all.length by cases s <;> decide),
    show tallyStart.minLength[s.order]? = some none by cases s <;> rfl,
    Option.map_some, Option.getD_some, low_fold, Option.toList_none, List.nil_append]
  have hmap : (classesIn m).map (lengthAt s.order) = valuesIn (.length s) m := by
    unfold valuesIn
    exact List.map_congr_left fun i hi => by rw [lengthAt_eq s (mem_classesIn.mp hi).1, measure_of_mem hi]
  rw [hmap]
  cases hx : (valuesIn (.length s) m).min? with
  | none => exact absurd (List.min?_eq_none_iff.mp hx) hne
  | some x => rfl

theorem filterMap_congr' {α β : Type} {f g : α → Option β} {l : List α} (h : ∀ x ∈ l, f x = g x) :
    l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.filterMap_cons, List.filterMap_cons, h x (List.mem_cons_self ..),
      ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem flatMap_congr' {α β : Type} {f g : α → List β} {l : List α} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h x (List.mem_cons_self ..),
      ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem measure_aces (c : HandClass) : Metric.measure .aces c = c.aces := rfl
theorem measure_kings (c : HandClass) : Metric.measure .kings c = c.kings := rfl
theorem measure_qj (c : HandClass) : Metric.measure .queensJacks c = c.queensJacks := rfl

theorem qjIndex_eq {i a k : Nat} (hi : i < HandClass.all.size) (hk : k < perRank + 1) :
    (qjIndex i == a * (perRank + 1) + k) = (HandClass.all[i]!.aces == a && HandClass.all[i]!.kings == k) := by
  have hkk := (fits hi).2.2.1
  unfold qjIndex
  rw [valueAt_eq _ hi, valueAt_eq _ hi, getElem!_pos HandClass.all i hi]
  generalize HandClass.all[i] = c at hkk ⊢
  rw [measure_aces, measure_kings]
  generalize c.aces = x at *
  generalize c.kings = y at *
  have hp : perRank = 4 := rfl
  rw [hp] at hk hkk ⊢
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
  omega

/-- The bounds' floors are the fewest HCP in queens and jacks of the classes in
the mask with each count of aces and kings. -/
theorem bounds_qjFloors {m : Nat} {B : Bounds} (h : bounds m = some B) : B.qjFloors = qjFloorsOf m := by
  rw [bounds_eq] at h
  rw [(boundsOf_some h).2.2.2]
  unfold qjFloorsOf
  apply flatMap_congr'; intro a ha
  apply filterMap_congr'; intro k hk
  rw [List.mem_range] at ha hk
  have hidx : a * (perRank + 1) + k < (perRank + 1) * (perRank + 1) := by
    have hp : perRank = 4 := rfl; rw [hp] at ha hk ⊢; omega
  have hl : ∀ i ∈ classesIn m, i < HandClass.all.size := fun i hi => (mem_classesIn.mp hi).1
  rw [Array.getD_eq_getD_getElem?, tally_qj,
    show tallyStart.qj = Array.replicate ((perRank + 1) * (perRank + 1)) none from rfl,
    Array.getElem?_replicate, ite_eq_left hidx, Option.map_some, Option.getD_some, low_fold, Option.toList_none,
    List.nil_append, List.filter_congr (fun i hi => qjIndex_eq (hl i hi) hk),
    List.map_congr_left (g := fun i => HandClass.all[i]!.queensJacks) (fun i hi => by
      have hi' := (List.mem_filter.mp hi).1
      rw [valueAt_eq _ (hl i hi'), ← measure_of_mem hi', measure_qj])]

/-- How many of the classes `l` have value `v` of `metric`. -/
def countOf (metric : Metric) (l : List Nat) (v : Nat) : Nat :=
  (l.filter fun i => HandClass.all[i]?.map metric.measure == some v).length

theorem valuesOf_getD (metric : Metric) {i : Nat} (hi : i < HandClass.all.size) :
    (valuesOf metric).getD i 0 = metric.measure HandClass.all[i] := by
  rw [valuesOf_eq]; simp [hi]

theorem counts_fold (metric : Metric) (values : Nat) (l : List Nat) (acc : Array Nat)
    (hl : ∀ i ∈ l, i < HandClass.all.size) (v : Nat) :
    (l.foldl (fun acc i => let v := (valuesOf metric).getD i 0
      if v < values then acc.modify v (· + 1) else acc) acc)[v]? =
      acc[v]?.map (· + if v < values then countOf metric l v else 0) := by
  induction l generalizing acc with
  | nil => simp [countOf]
  | cons i l ih =>
    have hi := hl i (List.mem_cons_self ..)
    rw [List.foldl_cons, ih _ (fun j hj => hl j (List.mem_cons_of_mem _ hj))]
    simp only [valuesOf_getD metric hi]
    have hc : countOf metric (i :: l) v = countOf metric l v +
        (if metric.measure HandClass.all[i] = v then 1 else 0) := by
      unfold countOf
      rw [List.filter_cons]
      simp only [Array.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq, beq_iff_eq]
      split <;> simp
    rw [hc]
    generalize metric.measure HandClass.all[i] = w
    by_cases e : w = v
    · subst e
      by_cases hw : w < values <;> simp only [hw, ↓reduceIte, Array.getElem?_modify] <;>
        cases acc[w]? <;> simp <;> omega
    · by_cases hw : w < values <;> by_cases hvv : v < values <;>
        simp only [hw, hvv, e, ↓reduceIte, Array.getElem?_modify] <;> cases acc[v]? <;> simp

/-- `counts` gives, for each value below `values`, how many classes in the
mask have it. -/
theorem counts_eq (m : Nat) (metric : Metric) (values v : Nat) :
    (counts m metric values)[v]? = if v < values then some (countOf metric (classesIn m) v) else none := by
  unfold counts
  rw [← Array.foldl_toList, counts_fold]
  · have : (members m HandClass.all.size).toList = classesIn m := by simp [members, classesIn]
    rw [this, Array.getElem?_replicate]
    split <;> simp [*]
  · intro i hi
    simp [members] at hi
    exact hi.1

end Mask
end Bid
