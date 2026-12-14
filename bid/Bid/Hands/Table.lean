import Bid.Hands.Mask

/-!
Tables over the universe, built once: for each metric, every class's value and
the mask of the classes with at least each value; for each comparison of two
suits, its mask. `Constraint.fastMask` builds a constraint's mask from them with
a few AND, OR and XOR of masks, and is proved equal to `Constraint.mask`.
`valuesOf` gives a metric's value for every class, read once. The placements
of each shape are kept too, and `placements` runs from them.
-/

namespace Bid

namespace Metric

/-- Every metric, each at its `index`. -/
def all : List Metric :=
  [hcp, totalPoints] ++ Suit.all.map supportPoints ++ [ruleOf20] ++ Suit.all.map length ++
    [shortness, doubletons, aces, kings, queensJacks]

def index : Metric → Nat
  | hcp => 0
  | totalPoints => 1
  | supportPoints t => 2 + t.order
  | ruleOf20 => 6
  | length s => 7 + s.order
  | shortness => 11
  | doubletons => 12
  | aces => 13
  | kings => 14
  | queensJacks => 15

theorem all_index (m : Metric) : all[m.index]? = some m := by
  cases m <;> (try rename_i t; cases t) <;> rfl

end Metric

/-- The mask of the classes a test holds for. -/
def maskOf (f : HandClass → Bool) : Nat := Mask.ofArray (HandClass.all.map f)

theorem testBit_maskOf (f : HandClass → Bool) (i : Nat) :
    (maskOf f).testBit i = (HandClass.all[i]?.map f).getD false := by
  rw [maskOf, Mask.testBit_ofArray]
  by_cases h : i < HandClass.all.size <;> simp [h, Array.getD_eq_getD_getElem?]

/-- A metric's value for every class, the greatest of them, and the masks of
the classes with at least `v`, for every `v` up to one past the greatest; each
mask is built the first time it is read. -/
structure MetricTable where
  values : Array Nat
  top : Nat
  atLeast : Array (Thunk Nat)

def MetricTable.build (m : Metric) : MetricTable :=
  let values := HandClass.all.map m.measure
  let top := values.foldl Max.max 0
  ⟨values, top, (Array.range (top + 2)).map fun v =>
    Thunk.mk fun _ => Mask.ofArray (values.map fun x => decide (x ≥ v))⟩

theorem thunk_get {α : Type} (f : Unit → α) : (Thunk.mk f).get = f () := rfl

/-- The tables of every metric, at its index; each is built the first time it
is read. -/
def metricTables : Array (Thunk MetricTable) :=
  Metric.all.toArray.map fun m => Thunk.mk fun _ => MetricTable.build m

theorem metricTables_index (m : Metric) :
    metricTables[m.index]?.map Thunk.get = some (MetricTable.build m) := by
  rw [metricTables, Array.getElem?_map, List.getElem?_toArray, Metric.all_index]
  rfl

/-- The value of `m` for every class. -/
def valuesOf (m : Metric) : Array Nat :=
  match metricTables[m.index]?.map Thunk.get with
  | some t => t.values
  | none => HandClass.all.map m.measure

theorem valuesOf_eq (m : Metric) : valuesOf m = HandClass.all.map m.measure := by
  rw [valuesOf, metricTables_index]
  rfl

/-- An entry of a table built over `0, …, n - 1` is the entry built for its index. -/
theorem getElem?_map_range {α : Type} (n v : Nat) (f : Nat → α) {x : α}
    (h : ((Array.range n).map f)[v]? = some x) : x = f v := by
  rw [Array.getElem?_map, Array.getElem?_range] at h
  split at h
  · cases h; rfl
  · cases h

/-- The classes with `m` at least `v`. -/
def atLeast (m : Metric) (v : Nat) : Nat :=
  match (metricTables[m.index]?.map Thunk.get).bind (·.atLeast[v]?) with
  | some x => x.get
  | none => maskOf fun c => decide (m.measure c ≥ v)

theorem atLeast_eq (m : Metric) (v : Nat) :
    atLeast m v = maskOf fun c => decide (m.measure c ≥ v) := by
  unfold atLeast
  rw [metricTables_index, Option.bind_some]
  split
  · rename_i x hx
    have := getElem?_map_range (f := fun v => Thunk.mk fun _ =>
      Mask.ofArray ((HandClass.all.map m.measure).map fun x => decide (x ≥ v))) _ v hx
    subst this
    rw [thunk_get, Array.map_map, maskOf, Function.comp_def]
  · rfl

/-- Every comparison of two suits, at its index. -/
def Longer.all : List Longer :=
  Suit.all.flatMap fun a => Suit.all.flatMap fun b => [false, true].map fun e => ⟨a, b, e⟩

def Longer.index (l : Longer) : Nat :=
  (l.longer.order * 4 + l.shorter.order) * 2 + if l.orEqual then 1 else 0

theorem Longer.all_index (l : Longer) : Longer.all[l.index]? = some l := by
  obtain ⟨a, b, e⟩ := l
  cases a <;> cases b <;> cases e <;> rfl

/-- The mask of every comparison, at its index; each is built the first time it
is read. -/
def longerTable : Array (Thunk Nat) := Longer.all.toArray.map fun l => Thunk.mk fun _ => maskOf l.holds

def longerMask (l : Longer) : Nat :=
  match longerTable[l.index]? with
  | some x => x.get
  | none => maskOf l.holds

theorem longerMask_eq (l : Longer) : longerMask l = maskOf l.holds := by
  rw [longerMask, longerTable, Array.getElem?_map, List.getElem?_toArray, Longer.all_index,
    Option.map_some]
  exact thunk_get _

/-- A test's mask has bit `i` exactly when class `i` exists and passes. -/
theorem testBit_maskOf_of_some {f : HandClass → Bool} {i : Nat} {c : HandClass}
    (hc : HandClass.all[i]? = some c) : (maskOf f).testBit i = f c := by
  rw [testBit_maskOf, hc]; rfl

theorem testBit_maskOf_of_none {f : HandClass → Bool} {i : Nat}
    (hc : HandClass.all[i]? = none) : (maskOf f).testBit i = false := by
  rw [testBit_maskOf, hc]; rfl

theorem testBit_full_of_some {i : Nat} {c : HandClass} (hc : HandClass.all[i]? = some c) :
    Mask.full.testBit i = true := by
  rw [Mask.testBit_full]
  exact decide_eq_true (Array.getElem?_eq_some_iff.mp hc).1

theorem testBit_full_of_none {i : Nat} (hc : HandClass.all[i]? = none) :
    Mask.full.testBit i = false := by
  rw [Mask.testBit_full]
  exact decide_eq_false (by simpa using Array.getElem?_eq_none_iff.mp hc)

/-- The classes whose metric is in the bound's range: those with at least its
floor, less those with more than its ceiling. -/
def Bound.fastMask (b : Bound) : Nat :=
  let lo := match b.range.min with
    | none => Mask.full
    | some l => atLeast b.metric l.toNat
  match b.range.max with
  | none => lo
  | some h => if h < 0 then 0 else lo ^^^ (lo &&& atLeast b.metric (h.toNat + 1))

theorem xor_self_and (a b : Bool) : (a ^^ (a && b)) = (a && !b) := by
  cases a <;> cases b <;> rfl

theorem Bound.testBit_fastMask (b : Bound) (i : Nat) :
    b.fastMask.testBit i = (HandClass.all[i]?.map b.holds).getD false := by
  obtain ⟨m, lo, hi⟩ := b
  cases hc : HandClass.all[i]? with
  | none =>
    simp only [Option.map_none, Option.getD_none, fastMask]
    cases lo <;> cases hi <;> simp only [] <;> (try split) <;>
      simp [Nat.testBit_xor, Nat.testBit_and, atLeast_eq, testBit_maskOf_of_none hc,
        testBit_full_of_none hc]
  | some c =>
    simp only [Option.map_some, Option.getD_some, fastMask, Bound.holds, Range.contains]
    cases lo <;> cases hi <;> simp only [] <;> (try split) <;>
      simp only [Nat.testBit_xor, Nat.testBit_and, atLeast_eq, testBit_maskOf_of_some hc,
        testBit_full_of_some hc, Nat.zero_testBit, Option.all_none, Option.all_some,
        Bool.true_and, Bool.and_true, xor_self_and, Bool.true_xor] <;>
      generalize m.measure c = v <;>
      (rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not, Bool.false_eq_true, false_iff, ge_iff_le, Nat.not_le]; omega)

/-- A fold of AND over masks has bit `i` when the start and every mask do. -/
theorem testBit_foldl_and (xs : List Nat) (a i : Nat) :
    (xs.foldl (· &&& ·) a).testBit i = (a.testBit i && xs.all (·.testBit i)) := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.testBit_and, Bool.and_assoc]

/-- A fold of OR over masks has bit `i` when the start or some mask does. -/
theorem testBit_foldl_or (xs : List Nat) (a i : Nat) :
    (xs.foldl (· ||| ·) a).testBit i = (a.testBit i || xs.any (·.testBit i)) := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.testBit_or, Bool.or_assoc]

def Term.fastMask (t : Term) : Nat :=
  (t.bounds.map Bound.fastMask ++ t.longer.map longerMask).foldl (· &&& ·) Mask.full

theorem Term.testBit_fastMask (t : Term) (i : Nat) :
    t.fastMask.testBit i = (HandClass.all[i]?.map t.holds).getD false := by
  rw [Term.fastMask, testBit_foldl_and, List.all_append, List.all_map, List.all_map]
  cases hc : HandClass.all[i]? with
  | none => simp [testBit_full_of_none hc]
  | some c =>
    simp only [testBit_full_of_some hc, Bool.true_and, Option.map_some, Option.getD_some,
      Term.holds, Function.comp_def, Bound.testBit_fastMask, hc, longerMask_eq,
      testBit_maskOf_of_some hc]

/-- The classes a constraint holds for, from the tables: `mask` (`fastMask_eq`). -/
def Constraint.fastMask (k : Constraint) : Nat :=
  (k.terms.map Term.fastMask).foldl (· ||| ·) 0

theorem Constraint.fastMask_eq (k : Constraint) : k.fastMask = k.mask := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Constraint.fastMask, testBit_foldl_or, List.any_map, testBit_mask]
  cases hc : HandClass.all[i]? with
  | none => simp [Function.comp_def, Term.testBit_fastMask, hc]
  | some c =>
    simp only [Nat.zero_testBit, Bool.false_or, Function.comp_def, Term.testBit_fastMask, hc,
      Option.map_some, Option.getD_some, Constraint.holds]

/-- How many lengths a suit can have: 0 to 13. -/
def lengthsPerSuit : Nat := handSize + 1

/-- A shape's place in `placementTable`: its lengths as digits. -/
def shapeKey (s : BySuit Nat) : Nat :=
  ((s.clubs * lengthsPerSuit + s.diamonds) * lengthsPerSuit + s.hearts) * lengthsPerSuit + s.spades

def shapeOfKey (k : Nat) : BySuit Nat :=
  let b := lengthsPerSuit
  ⟨k / (b * b * b) % b, k / (b * b) % b, k / b % b, k % b⟩

/-- The placements of every shape by strength, at its key, with the shape each
was built for; each is built the first time it is read. -/
def placementTable : Array (BySuit Nat × Thunk (List (Strength × List (List Nat)))) :=
  (Array.range (lengthsPerSuit ^ Suit.all.length)).map fun k =>
    (shapeOfKey k, Thunk.mk fun _ => placementsByStrength (shapeOfKey k))

/-- Each entry of the table is the placements of the shape it was built for. -/
theorem placementTable_spec {k : Nat} {e : BySuit Nat × Thunk (List (Strength × List (List Nat)))}
    (h : placementTable[k]? = some e) : e.2.get = placementsByStrength e.1 := by
  have := getElem?_map_range (n := lengthsPerSuit ^ Suit.all.length) (f := fun k =>
    (shapeOfKey k, Thunk.mk fun _ => placementsByStrength (shapeOfKey k))) _ h
  rw [this, thunk_get]

/-- `placementsByStrength`, from `table` when the entry at the shape's key was
built for it. -/
def placementsByStrengthIn (table : Array (BySuit Nat × Thunk (List (Strength × List (List Nat)))))
    (shape : BySuit Nat) : List (Strength × List (List Nat)) :=
  match table[shapeKey shape]? with
  | some e => if e.1 = shape then e.2.get else placementsByStrength shape
  | none => placementsByStrength shape

theorem placementsByStrengthIn_eq (table : Array (BySuit Nat × Thunk (List (Strength × List (List Nat)))))
    (spec : ∀ (k : Nat) (e : BySuit Nat × Thunk (List (Strength × List (List Nat)))),
      table[k]? = some e → e.2.get = placementsByStrength e.1) (shape : BySuit Nat) :
    placementsByStrengthIn table shape = placementsByStrength shape := by
  unfold placementsByStrengthIn
  split
  · rename_i e h
    split
    · rename_i same
      rw [spec _ e h, same]
    · rfl
  · rfl

def placementsByStrengthKept (shape : BySuit Nat) : List (Strength × List (List Nat)) :=
  placementsByStrengthIn placementTable shape

theorem placementsByStrengthKept_eq (shape : BySuit Nat) :
    placementsByStrengthKept shape = placementsByStrength shape :=
  placementsByStrengthIn_eq _ (fun _ _ h => placementTable_spec h) shape

/-- `placements`, from the kept placements of its shape. -/
def placementsKept (c : HandClass) : List Placement := placementsAt (placementsByStrengthKept c.shape) c

@[csimp] theorem placements_eq_placementsKept : @placements = @placementsKept := by
  funext c
  rw [placementsKept, placementsByStrengthKept_eq, placements]

/-- A `v` in `lo, …, hi - 1` that `p` holds for and, below `hi`, not for
`v + 1`, found by halving, for a `p` that holds at `lo` (`lastTrue_spec`). For a
`p` that once false stays false, the greatest `v` it holds for. -/
def lastTrue (p : Nat → Bool) (lo hi : Nat) : Nat :=
  if lo + 1 < hi then
    let mid := (lo + hi) / 2
    if p mid then lastTrue p mid hi else lastTrue p lo mid
  else lo
termination_by hi - lo

theorem lastTrue_spec (p : Nat → Bool) (lo hi : Nat) (h0 : p lo = true) (hlt : lo < hi) :
    lo ≤ lastTrue p lo hi ∧ lastTrue p lo hi < hi ∧ p (lastTrue p lo hi) = true ∧
      (lastTrue p lo hi + 1 < hi → p (lastTrue p lo hi + 1) = false) := by
  induction lo, hi using lastTrue.induct p with
  | case1 lo hi hstep mid hmid ih =>
    have hmd : mid = (lo + hi) / 2 := rfl
    have e : lastTrue p lo hi = lastTrue p mid hi := by
      rw [lastTrue]; simp only [hstep, ↓reduceIte, ← hmd, hmid]
    rw [e]
    have := ih hmid (by omega)
    exact ⟨by omega, this.2.1, this.2.2.1, this.2.2.2⟩
  | case2 lo hi hstep mid hmid ih =>
    have hmd : mid = (lo + hi) / 2 := rfl
    have hf : p mid = false := by simpa using hmid
    have e : lastTrue p lo hi = lastTrue p lo mid := by
      rw [lastTrue]; simp only [hstep, ↓reduceIte, ← hmd, hf, Bool.false_eq_true]
    rw [e]
    have := ih h0 (by omega)
    refine ⟨this.1, by omega, this.2.2.1, fun _ => ?_⟩
    by_cases h : lastTrue p lo mid + 1 < mid
    · exact this.2.2.2 h
    · have : lastTrue p lo mid + 1 = mid := by omega
      rw [this]; exact hf
  | case3 lo hi hstep =>
    have e : lastTrue p lo hi = lo := by rw [lastTrue]; simp only [hstep, ↓reduceIte]
    rw [e]
    exact ⟨Nat.le_refl _, hlt, h0, fun h => absurd h hstep⟩

theorem ne_zero_iff_testBit (x : Nat) : x ≠ 0 ↔ ∃ i, x.testBit i = true := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    apply h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit]
    cases hb : x.testBit i
    · rfl
    · exact absurd ⟨i, hb⟩ hn
  · rintro ⟨i, hi⟩ rfl
    rw [Nat.zero_testBit] at hi
    cases hi

theorem and_eq_self_iff (a b : Nat) : (a &&& b == a) = true ↔ ∀ i, a.testBit i = true → b.testBit i = true := by
  rw [beq_iff_eq]
  constructor
  · intro h i hi
    have := congrArg (·.testBit i) h
    simp only [Nat.testBit_and, hi, Bool.true_and] at this
    exact this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases hi : a.testBit i
    · rfl
    · simp [h i hi]

theorem and_ne_zero_iff (a b : Nat) : (a &&& b != 0) = true ↔ ∃ i, a.testBit i = true ∧ b.testBit i = true := by
  rw [bne_iff_ne, ne_zero_iff_testBit]
  simp [Nat.testBit_and]

/-- Every value of an array is at most its fold of `max` from 0. -/
theorem le_foldl_max (xs : Array Nat) (x : Nat) (h : x ∈ xs) : x ≤ xs.foldl Max.max 0 := by
  rw [← Array.foldl_toList]
  have h := Array.mem_toList_iff.mpr h
  suffices ∀ (l : List Nat) (a : Nat), x ∈ l ∨ x ≤ a → x ≤ l.foldl Max.max a from this _ _ (Or.inl h)
  intro l
  induction l with
  | nil => intro a h; simpa using h
  | cons y ys ih =>
    intro a h
    apply ih
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (Nat.le_max_right _ _)
      · exact Or.inl h
    · exact Or.inr (Nat.le_trans h (Nat.le_max_left _ _))

/-- The greatest value of a metric over every class, from its table. -/
def Metric.top (m : Metric) : Nat :=
  match metricTables[m.index]?.map Thunk.get with
  | some t => t.top
  | none => (HandClass.all.map m.measure).foldl Max.max 0

theorem Metric.top_eq (m : Metric) : m.top = (HandClass.all.map m.measure).foldl Max.max 0 := by
  rw [Metric.top, metricTables_index]
  rfl

theorem Metric.measure_le_top (m : Metric) {i : Nat} {c : HandClass} (hc : HandClass.all[i]? = some c) :
    m.measure c ≤ m.top := by
  rw [Metric.top_eq]
  apply le_foldl_max
  exact Array.mem_map.mpr ⟨c, Array.mem_of_getElem? hc, rfl⟩


theorem testBit_atLeast (m : Metric) (v i : Nat) :
    (atLeast m v).testBit i = (HandClass.all[i]?.map fun c => decide (m.measure c ≥ v)).getD false := by
  rw [atLeast_eq, testBit_maskOf]

namespace Mask

/-- The least and greatest value of a metric over the classes in a mask; none
for an empty mask (`spread_spec`, `spread_eq_none`). The least is the greatest
`v` whose at-least mask holds every class in it, the greatest the greatest `v`
whose at-least mask holds one, each found by halving (`lastTrue`). -/
def spread (m : Nat) (metric : Metric) : Option (Nat × Nat) :=
  let m := m &&& Mask.full
  if m == 0 then none
  else
    let hi := metric.top + 2
    some (lastTrue (fun v => m &&& atLeast metric v == m) 0 hi,
      lastTrue (fun v => m &&& atLeast metric v != 0) 0 hi)

theorem spread_eq_none (m : Nat) (metric : Metric) : spread m metric = none ↔ m &&& Mask.full = 0 := by
  unfold spread
  by_cases h : m &&& Mask.full = 0 <;> simp [h]

/-- A bit of `m &&& full` is a class in `m`. -/
theorem testBit_and_full {m i : Nat} (h : (m &&& Mask.full).testBit i = true) :
    m.testBit i = true ∧ ∃ c, HandClass.all[i]? = some c := by
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_full, decide_eq_true_eq] at h
  exact ⟨h.1, _, Array.getElem?_eq_getElem h.2⟩

/-- What `spread` gives: every class in the mask has a value between the two,
and some class in it has each. -/
theorem spread_spec (m : Nat) (metric : Metric) (lo hi : Nat) (h : spread m metric = some (lo, hi)) :
    (∀ i c, m.testBit i = true → HandClass.all[i]? = some c →
      lo ≤ metric.measure c ∧ metric.measure c ≤ hi) ∧
    (∃ i c, m.testBit i = true ∧ HandClass.all[i]? = some c ∧ metric.measure c = lo) ∧
    (∃ i c, m.testBit i = true ∧ HandClass.all[i]? = some c ∧ metric.measure c = hi) := by
  unfold spread at h
  generalize hm : m &&& Mask.full = m' at h
  by_cases hz : m' = 0
  · simp [hz] at h
  simp only [hz, beq_iff_eq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨hlo, hhi⟩ := h
  -- a class in `m` is a bit of `m'`, and back
  have inM' : ∀ i c, m.testBit i = true → HandClass.all[i]? = some c → m'.testBit i = true := by
    intro i c hb hc
    rw [← hm, Nat.testBit_and, hb, testBit_full_of_some hc]; rfl
  have ofM' : ∀ i, m'.testBit i = true → m.testBit i = true ∧ ∃ c, HandClass.all[i]? = some c := by
    intro i hb; rw [← hm] at hb; exact testBit_and_full hb
  obtain ⟨i0, hi0⟩ := (ne_zero_iff_testBit m').mp hz
  obtain ⟨_, c0, hc0⟩ := ofM' i0 hi0
  -- the least
  have P_iff : ∀ v, (m' &&& atLeast metric v == m') = true ↔
      ∀ i c, m.testBit i = true → HandClass.all[i]? = some c → v ≤ metric.measure c := by
    intro v
    rw [and_eq_self_iff]
    constructor
    · intro hp i c hb hc
      have := hp i (inM' i c hb hc)
      rw [testBit_atLeast, hc] at this
      simpa using this
    · intro hp i hb
      obtain ⟨hb, c, hc⟩ := ofM' i hb
      rw [testBit_atLeast, hc]
      simpa using hp i c hb hc
  have Q_iff : ∀ v, (m' &&& atLeast metric v != 0) = true ↔
      ∃ i c, m.testBit i = true ∧ HandClass.all[i]? = some c ∧ v ≤ metric.measure c := by
    intro v
    rw [and_ne_zero_iff]
    constructor
    · rintro ⟨i, hb, ha⟩
      obtain ⟨hb', c, hc⟩ := ofM' i hb
      rw [testBit_atLeast, hc] at ha
      exact ⟨i, c, hb', hc, by simpa using ha⟩
    · rintro ⟨i, c, hb, hc, hv⟩
      refine ⟨i, inM' i c hb hc, ?_⟩
      rw [testBit_atLeast, hc]
      simpa using hv
  have top0 := Metric.measure_le_top metric hc0
  have sl := lastTrue_spec (fun v => m' &&& atLeast metric v == m') 0 (metric.top + 2)
    ((P_iff 0).mpr fun _ _ _ _ => Nat.zero_le _) (by omega)
  have sh := lastTrue_spec (fun v => m' &&& atLeast metric v != 0) 0 (metric.top + 2)
    ((Q_iff 0).mpr ⟨i0, c0, (ofM' i0 hi0).1, hc0, Nat.zero_le _⟩) (by omega)
  rw [hlo] at sl
  rw [hhi] at sh
  obtain ⟨_, _, plo, plo1⟩ := sl
  obtain ⟨_, _, qhi, qhi1⟩ := sh
  have allLo := (P_iff lo).mp plo
  obtain ⟨j, d, hj, hd, hjv⟩ := (Q_iff hi).mp qhi
  -- `lo` and `hi` are at most the top, as some class is in `m`
  have loTop : lo ≤ metric.top :=
    Nat.le_trans (allLo i0 c0 (ofM' i0 hi0).1 hc0) top0
  have hiTop : hi ≤ metric.top := Nat.le_trans hjv (Metric.measure_le_top metric hd)
  have notLo1 := plo1 (by omega)
  have notHi1 := qhi1 (by omega)
  refine ⟨fun i c hb hc => ⟨allLo i c hb hc, ?_⟩, ?_, ⟨j, d, hj, hd, ?_⟩⟩
  · apply Classical.byContradiction; intro hn
    have := (Q_iff (hi + 1)).mpr ⟨i, c, hb, hc, by omega⟩
    rw [notHi1] at this; cases this
  · apply Classical.byContradiction; intro hn
    apply absurd notLo1
    rw [Bool.not_eq_false]
    apply (P_iff (lo + 1)).mpr
    intro i c hb hc
    have := allLo i c hb hc
    have : metric.measure c ≠ lo := fun e => hn ⟨i, c, hb, hc, e⟩
    omega
  · apply Classical.byContradiction; intro hn
    have := (Q_iff (hi + 1)).mpr ⟨j, d, hj, hd, by omega⟩
    rw [notHi1] at this; cases this

end Mask


end Bid
