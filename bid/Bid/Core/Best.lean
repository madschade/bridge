/-!
`best`: the element of a list that fits and that no other fitting element beats,
the first written among equals. Proved for any `beats` that is irreflexive and
transitive.

`bestMasks`: `best` for many tests at once. Test `i` of an element is bit `i`
of its mask; out comes each element with the mask of the tests for which it is
the one `best` picks (`testBit_bestMasks`).
-/

namespace Bid

variable {α : Type}

def best (fits : α → Bool) (beats : α → α → Bool) (l : List α) : Option α :=
  l.foldl (init := none) fun acc x =>
    if fits x then
      match acc with
      | none => some x
      | some y => if beats x y then some x else acc
    else acc

private def step (fits : α → Bool) (beats : α → α → Bool) (acc : Option α) (x : α) : Option α :=
  if fits x then
    match acc with
    | none => some x
    | some y => if beats x y then some x else acc
  else acc

/-- What the fold keeps: none while nothing seen fits; else a fitting element
seen, which no fitting element seen beats. -/
private def Inv (fits : α → Bool) (beats : α → α → Bool) (seen : List α) : Option α → Prop
  | none => ∀ y ∈ seen, fits y = false
  | some a => a ∈ seen ∧ fits a = true ∧ ∀ y ∈ seen, fits y = true → beats y a = false

private theorem inv_step (fits : α → Bool) (beats : α → α → Bool)
    (irrefl : ∀ a, beats a a = false)
    (trans : ∀ a b c, beats a b = true → beats b c = true → beats a c = true)
    (seen : List α) (acc : Option α) (x : α) (h : Inv fits beats seen acc) :
    Inv fits beats (seen ++ [x]) (step fits beats acc x) := by
  unfold step
  by_cases hx : fits x = true
  · simp only [hx, ite_true]
    cases acc with
    | none =>
      simp only [Inv] at h ⊢
      refine ⟨by simp, hx, ?_⟩
      intro y hy hfy
      simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · simp [h y hy] at hfy
      · exact irrefl y
    | some a =>
      obtain ⟨ha, hfa, hbest⟩ := h
      by_cases hxa : beats x a = true
      · simp only [hxa, ite_true, Inv]
        refine ⟨by simp, hx, ?_⟩
        intro y hy hfy
        simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · cases hyx : beats y x
          · rfl
          · have := trans y x a hyx hxa
            simp [hbest y hy hfy] at this
        · exact irrefl y
      · simp only [Bool.not_eq_true] at hxa
        simp only [hxa, Inv]
        refine ⟨by simp [ha], hfa, ?_⟩
        intro y hy hfy
        simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · exact hbest y hy hfy
        · exact hxa
  · simp only [Bool.not_eq_true] at hx
    simp only [hx]
    cases acc with
    | none =>
      simp only [Inv] at h ⊢
      intro y hy
      simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact h y hy
      · exact hx
    | some a =>
      obtain ⟨ha, hfa, hbest⟩ := h
      refine ⟨by simp [ha], hfa, ?_⟩
      intro y hy hfy
      simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact hbest y hy hfy
      · simp [hx] at hfy

private theorem inv_foldl (fits : α → Bool) (beats : α → α → Bool)
    (irrefl : ∀ a, beats a a = false)
    (trans : ∀ a b c, beats a b = true → beats b c = true → beats a c = true)
    (l seen : List α) (acc : Option α) (h : Inv fits beats seen acc) :
    Inv fits beats (seen ++ l) (l.foldl (step fits beats) acc) := by
  induction l generalizing seen acc with
  | nil => simpa using h
  | cons x xs ih =>
    have := ih (seen ++ [x]) (step fits beats acc x) (inv_step fits beats irrefl trans seen acc x h)
    simpa using this

/-- What `best` picks fits, comes from the list, and no fitting element beats it. -/
theorem best_some {fits : α → Bool} {beats : α → α → Bool}
    (irrefl : ∀ a, beats a a = false)
    (trans : ∀ a b c, beats a b = true → beats b c = true → beats a c = true)
    {l : List α} {a : α} (h : best fits beats l = some a) :
    a ∈ l ∧ fits a = true ∧ ∀ y ∈ l, fits y = true → beats y a = false := by
  have := inv_foldl fits beats irrefl trans l [] none (by simp [Inv])
  simp only [List.nil_append] at this
  have e : best fits beats l = l.foldl (step fits beats) none := rfl
  rw [e] at h
  rw [h] at this
  exact this

/-- `best` picks nothing only when nothing fits. -/
theorem best_none {fits : α → Bool} {beats : α → α → Bool}
    (irrefl : ∀ a, beats a a = false)
    (trans : ∀ a b c, beats a b = true → beats b c = true → beats a c = true)
    {l : List α} (h : best fits beats l = none) : ∀ y ∈ l, fits y = false := by
  have := inv_foldl fits beats irrefl trans l [] none (by simp [Inv])
  simp only [List.nil_append] at this
  have e : best fits beats l = l.foldl (step fits beats) none := rfl
  rw [e] at h
  rw [h] at this
  exact this

/-- Two tests that agree on every element pick the same one. -/
theorem best_congr {f g : α → Bool} (beats : α → α → Bool) (l : List α)
    (h : ∀ x ∈ l, f x = g x) : best f beats l = best g beats l := by
  unfold best
  generalize (none : Option α) = acc
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [h x (by simp)]
    exact ih (fun y hy => h y (by simp [hy])) _

/-- `best` over the images of `l` under `f` is the image of `best` over `l`,
tested and compared through `f`. -/
theorem best_map {β : Type} (f : β → α) (fits : α → Bool) (beats : α → α → Bool) (l : List β) :
    best fits beats (l.map f) = (best (fits ∘ f) (fun a b => beats (f a) (f b)) l).map f := by
  unfold best
  rw [List.foldl_map]
  generalize hA : (fun (acc : Option α) (x : β) => if fits (f x) then
        (match acc with | none => some (f x) | some y => if beats (f x) y then some (f x) else acc) else acc) = A
  generalize hB : (fun (acc : Option β) (x : β) => if (fits ∘ f) x then
        (match acc with | none => some x | some y => if beats (f x) (f y) then some x else acc) else acc) = B
  have step : ∀ acc x, A (acc.map f) x = (B acc x).map f := by
    intro acc x
    subst hA hB
    by_cases hx : fits (f x) = true
    · cases acc with
      | none => simp [hx]
      | some y => by_cases hb : beats (f x) (f y) = true <;> simp [hx, hb]
    · simp [hx]
  suffices ∀ acc : Option β, l.foldl A (acc.map f) = (l.foldl B acc).map f from this none
  intro acc
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, step, ih]

/-- Leaving out elements that do not fit changes nothing: `best` only ever
takes one that fits. -/
theorem best_filter (fits : α → Bool) (beats : α → α → Bool) (q : α → Bool) (l : List α)
    (h : ∀ x, fits x = true → q x = true) : best fits beats (l.filter q) = best fits beats l := by
  unfold best
  generalize (none : Option α) = acc
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    by_cases hq : q x = true
    · simp only [List.filter_cons, hq, ↓reduceIte, List.foldl_cons]
      exact ih _
    · have hf : fits x = false := by
        cases hfx : fits x
        · rfl
        · exact absurd (h x hfx) hq
      simp only [List.filter_cons, hq, List.foldl_cons, hf]
      exact ih _

/-! ## `best` over masks -/

/-- The OR of the masks of the elements that `P` holds for. -/
def orWhere (P : α → Bool) : List (α × Nat) → Nat
  | [] => 0
  | (y, m) :: rest => (if P y then m else 0) ||| orWhere P rest

theorem testBit_orWhere (P : α → Bool) (acc : List (α × Nat)) (i : Nat) :
    (orWhere P acc).testBit i = acc.any fun e => P e.1 && e.2.testBit i := by
  induction acc with
  | nil => simp [orWhere]
  | cons e rest ih =>
    obtain ⟨y, m⟩ := e
    simp only [orWhere, Nat.testBit_or, ih, List.any_cons]
    cases P y <;> simp

/-- One element more: the classes it fits and nothing seen did, and those it
fits whose pick so far it beats, move to it. -/
def bestMasksStep (mask : α → Nat) (beats : α → α → Bool)
    (st : List (α × Nat) × Nat) (x : α) : List (α × Nat) × Nat :=
  let f := mask x
  let moved := orWhere (beats x) st.1 &&& f
  (st.1.map (fun e => (e.1, if beats x e.1 then e.2 ^^^ (e.2 &&& f) else e.2)) ++
      [(x, (f ^^^ (f &&& st.2)) ||| moved)],
    st.2 ||| f)

/-- Each element, with the mask of the tests for which `best` picks it. -/
def bestMasks (mask : α → Nat) (beats : α → α → Bool) (l : List α) : List (α × Nat) :=
  (l.foldl (bestMasksStep mask beats) ([], 0)).1

/-- What the masks say about test `i`: each set bit belongs to `best`'s pick so
far, the pick has a set bit, and the union is set exactly when something fits. -/
private def MaskInv (i : Nat) (st : List (α × Nat) × Nat) (r : Option α) : Prop :=
  (∀ e ∈ st.1, e.2.testBit i = true → r = some e.1) ∧
  (∀ a, r = some a → ∃ e ∈ st.1, e.1 = a ∧ e.2.testBit i = true) ∧
  st.2.testBit i = r.isSome

private theorem maskInv_step (mask : α → Nat) (beats : α → α → Bool) (i : Nat)
    (st : List (α × Nat) × Nat) (r : Option α) (x : α) (h : MaskInv i st r) :
    MaskInv i (bestMasksStep mask beats st x) (step (fun y => (mask y).testBit i) beats r x) := by
  obtain ⟨hset, hhas, hany⟩ := h
  have xorAnd : ∀ a b : Bool, (a ^^ (a && b)) = (a && !b) := by decide
  unfold bestMasksStep step
  by_cases hf : (mask x).testBit i = true
  · simp only [hf, ite_true]
    cases r with
    | none =>
      have off : ∀ e ∈ st.1, e.2.testBit i = false := fun e he => by
        cases hb : e.2.testBit i
        · rfl
        · exact absurd (hset e he hb) (by simp)
      refine ⟨?_, ?_, ?_⟩
      · intro e he hb
        simp only [List.mem_append, List.mem_map, List.mem_singleton] at he
        rcases he with ⟨e', he', rfl⟩ | rfl
        · simp only at hb
          have h0 := off e' he'
          split at hb <;> simp [Nat.testBit_xor, Nat.testBit_and, h0] at hb
        · rfl
      · intro a ha
        simp only [Option.some.injEq] at ha
        subst ha
        refine ⟨(x, (mask x ^^^ (mask x &&& st.2)) ||| (orWhere (beats x) st.1 &&& mask x)), by simp, rfl, ?_⟩
        simp [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, hf, hany]
      · simp [Nat.testBit_or, hany, hf]
    | some a =>
      by_cases hxa : beats x a = true
      · simp only [hxa, ite_true]
        refine ⟨?_, ?_, ?_⟩
        · intro e he hb
          simp only [List.mem_append, List.mem_map, List.mem_singleton] at he
          rcases he with ⟨e', he', rfl⟩ | rfl
          · simp only at hb
            by_cases hb' : e'.2.testBit i = true
            · have := hset e' he' hb'
              simp only [Option.some.injEq] at this
              subst this
              simp [hxa, Nat.testBit_xor, Nat.testBit_and, hf] at hb
            · split at hb
              · simp_all [Nat.testBit_xor, Nat.testBit_and]
              · simp_all
          · rfl
        · intro b hb
          simp only [Option.some.injEq] at hb
          subst hb
          obtain ⟨e, he, rfl, hbit⟩ := hhas a rfl
          refine ⟨(x, (mask x ^^^ (mask x &&& st.2)) ||| (orWhere (beats x) st.1 &&& mask x)), by simp, rfl, ?_⟩
          simp only [Nat.testBit_or, Nat.testBit_and, testBit_orWhere, hf, Bool.and_true]
          exact Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨e, he, by simp [hxa, hbit]⟩))
        · simp [Nat.testBit_or, hany, hf]
      · simp only [Bool.not_eq_true] at hxa
        simp only [hxa]
        have moved : (orWhere (beats x) st.1 &&& mask x).testBit i = false := by
          rw [Nat.testBit_and, testBit_orWhere]
          apply Bool.eq_false_iff.mpr
          intro hm
          simp only [Bool.and_eq_true, List.any_eq_true] at hm
          obtain ⟨⟨e, he, hbe⟩, _⟩ := hm
          have := hset e he hbe.2
          simp only [Option.some.injEq] at this
          subst this
          simp [hxa] at hbe
        refine ⟨?_, ?_, ?_⟩
        · intro e he hb
          simp only [List.mem_append, List.mem_map, List.mem_singleton] at he
          rcases he with ⟨e', he', rfl⟩ | rfl
          · simp only at hb
            split at hb
            · simp only [Nat.testBit_xor, Nat.testBit_and, xorAnd] at hb
              exact hset e' he' (by simp_all)
            · exact hset e' he' hb
          · simp only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, moved, hf, hany,
              Option.isSome_some, xorAnd] at hb
            simp at hb
        · intro b hb
          obtain ⟨e, he, rfl, hbit⟩ := hhas b hb
          refine ⟨(e.1, if beats x e.1 then e.2 ^^^ (e.2 &&& mask x) else e.2), ?_, rfl, ?_⟩
          · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨e, he, rfl⟩))
          · have hae : a = e.1 := Option.some.inj hb
            subst hae
            simp [hxa, hbit]
        · simp [Nat.testBit_or, hany, hf]
  · simp only [Bool.not_eq_true] at hf
    simp only [hf]
    refine ⟨?_, ?_, ?_⟩
    · intro e he hb
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at he
      rcases he with ⟨e', he', rfl⟩ | rfl
      · simp only at hb
        split at hb
        · simp only [Nat.testBit_xor, Nat.testBit_and, hf, Bool.and_false, Bool.xor_false] at hb
          exact hset e' he' hb
        · exact hset e' he' hb
      · simp [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, hf] at hb
    · intro a ha
      obtain ⟨e, he, rfl, hbit⟩ := hhas a ha
      refine ⟨(e.1, if beats x e.1 then e.2 ^^^ (e.2 &&& mask x) else e.2), ?_, rfl, ?_⟩
      · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨e, he, rfl⟩))
      · split <;> simp [Nat.testBit_xor, Nat.testBit_and, hf, hbit]
    · simp [Nat.testBit_or, hany, hf]

private theorem maskInv_foldl (mask : α → Nat) (beats : α → α → Bool) (i : Nat) (l : List α)
    (st : List (α × Nat) × Nat) (r : Option α) (h : MaskInv i st r) :
    MaskInv i (l.foldl (bestMasksStep mask beats) st) (l.foldl (step (fun y => (mask y).testBit i) beats) r) := by
  induction l generalizing st r with
  | nil => exact h
  | cons x xs ih => exact ih _ _ (maskInv_step mask beats i st r x h)

/-- Bit `i` of the masks of the elements `P` holds for is set exactly when
`best`, testing each element by bit `i` of its mask, picks one `P` holds for. -/
theorem testBit_bestMasks (mask : α → Nat) (beats : α → α → Bool) (l : List α) (P : α → Bool) (i : Nat) :
    (orWhere P (bestMasks mask beats l)).testBit i = (best (fun y => (mask y).testBit i) beats l).any P := by
  have h := maskInv_foldl mask beats i l ([], 0) none ⟨by simp, by simp, by simp⟩
  obtain ⟨hset, hhas, _⟩ := h
  have e : best (fun y => (mask y).testBit i) beats l = l.foldl (step (fun y => (mask y).testBit i) beats) none := rfl
  rw [testBit_orWhere, bestMasks, e]
  rw [Bool.eq_iff_iff]
  constructor
  · intro hx
    obtain ⟨e', he', hb⟩ := List.any_eq_true.mp hx
    simp only [Bool.and_eq_true] at hb
    rw [hset e' he' hb.2]
    simpa using hb.1
  · intro hx
    cases hr : l.foldl (step (fun y => (mask y).testBit i) beats) none with
    | none => rw [hr] at hx; simp at hx
    | some a =>
      rw [hr] at hx
      obtain ⟨e', he', h1, hb⟩ := hhas a hr
      simp only [Option.any_some] at hx
      exact List.any_eq_true.mpr ⟨e', he', by simp [h1, hx, hb]⟩

end Bid
