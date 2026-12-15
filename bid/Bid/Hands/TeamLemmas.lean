import Bid.Hands.Team

/-!
`Team.count`, the constraint for `team-aces` and `team-kings`, proved against
the verdict on each class (`verdictOf`).

- `count_holds`: for every class some hand has, wherever partner can hold
  something opposite it, `count` holds exactly when the verdict is true.
- `runs_contains`: the ranges `runs` gives cover exactly the counts it is given.
- `count_fold`: `count`'s pass over the counts of its honour gives the pure
  counts (`isPure`), the counts never dealt (`isNever`) and every count's terms.
- `othStep_built`: its inner pass groups each count of the other honour under
  its HCP bound (`keyOf`) and adds the terms of exact HCP where ranges overlap
  (`extrasOf`).
- `holds_resolve_aces`, `holds_resolve_kings`: so `team-aces` and `team-kings`
  resolve correctly against any bounds on partner.
- `termsAt_own`, `termsAt_other`: a count's terms hold for a class with that
  count as its verdict says, and never for a class with another count.

`classes_dealt`, that every class holds at most four aces and four kings, at
most `qjHcp` in queens and jacks and at least its aces' and kings' HCP, is
checked with `native_decide`, which trusts Lean's compiled code.
-/
namespace Bid
namespace Team

/-- One count of `runs`' pass: it extends the last span when it follows it,
else starts one. -/
def spanStep (acc : List (Nat × Nat)) (n : Nat) : List (Nat × Nat) :=
  match acc.getLast? with
  | some (lo, hi) => if hi + 1 == n then acc.dropLast ++ [(lo, n)] else acc ++ [(n, n)]
  | none => [(n, n)]

/-- Some span of `acc` reaches `v`. -/
def Covers (acc : List (Nat × Nat)) (v : Nat) : Prop := ∃ s ∈ acc, s.1 ≤ v ∧ v ≤ s.2

theorem spanStep_spec (acc : List (Nat × Nat)) (n : Nat) (hacc : ∀ s ∈ acc, s.1 ≤ s.2) :
    (∀ s ∈ spanStep acc n, s.1 ≤ s.2) ∧ ∀ v, Covers (spanStep acc n) v ↔ Covers acc v ∨ v = n := by
  unfold spanStep Covers
  cases hl : acc.getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff] at hl; subst hl
    simp only [List.mem_singleton, forall_eq, Nat.le_refl, List.not_mem_nil, false_and, exists_false,
      false_or, true_and, exists_eq_left]
    intro v; omega
  | some s =>
    obtain ⟨lo, hi⟩ := s
    obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hl
    have hlh : lo ≤ hi := hacc (lo, hi) (by simp)
    simp only [List.dropLast_concat]
    by_cases hn : hi + 1 = n
    · simp only [hn, beq_self_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton]
      refine ⟨fun s hs => ?_, fun v => ?_⟩
      · rcases hs with hs | rfl
        · exact hacc s (by simp [hs])
        · show lo ≤ n; omega
      · constructor
        · rintro ⟨s, hs | rfl, h1, h2⟩
          · exact Or.inl ⟨s, Or.inl hs, h1, h2⟩
          · by_cases hv : v = n
            · exact Or.inr hv
            · exact Or.inl ⟨(lo, hi), Or.inr rfl, h1, by simp at h2 ⊢; omega⟩
        · rintro (⟨s, hs | rfl, h1, h2⟩ | rfl)
          · exact ⟨s, Or.inl hs, h1, h2⟩
          · exact ⟨(lo, n), Or.inr rfl, h1, by simp at h2 ⊢; omega⟩
          · exact ⟨(lo, v), Or.inr rfl, by simp; omega, Nat.le_refl _⟩
    · have : (hi + 1 == n) = false := by simp [hn]
      simp only [this, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton]
      refine ⟨fun s hs => ?_, fun v => ?_⟩
      · rcases hs with hs | rfl
        · exact hacc s (by simp [hs])
        · exact Nat.le_refl _
      · constructor
        · rintro ⟨s, hs | rfl, h1, h2⟩
          · exact Or.inl ⟨s, hs, h1, h2⟩
          · exact Or.inr (Nat.le_antisymm h2 h1)
        · rintro (⟨s, hs, h1, h2⟩ | rfl)
          · exact ⟨s, Or.inl hs, h1, h2⟩
          · exact ⟨(v, v), Or.inr rfl, Nat.le_refl _, Nat.le_refl _⟩

theorem spans_spec (l : List Nat) (acc : List (Nat × Nat)) (hacc : ∀ s ∈ acc, s.1 ≤ s.2) :
    (∀ s ∈ l.foldl spanStep acc, s.1 ≤ s.2) ∧ ∀ v, Covers (l.foldl spanStep acc) v ↔ Covers acc v ∨ v ∈ l := by
  induction l generalizing acc with
  | nil => exact ⟨hacc, fun v => by simp⟩
  | cons n l ih =>
    obtain ⟨h1, h2⟩ := spanStep_spec acc n hacc
    obtain ⟨ih1, ih2⟩ := ih _ h1
    refine ⟨ih1, fun v => ?_⟩
    rw [List.foldl_cons, ih2, h2, List.mem_cons]
    constructor
    · rintro ((h | h) | h); exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)
    · rintro (h | h | h); exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr h

/-- Some range of `runs l` holds a count `v` of at most four exactly when `v`
is in `l`. -/
theorem runs_contains (l : List Nat) {v : Nat} (hv : v ≤ perRank) :
    (runs l).any (·.contains v) = true ↔ v ∈ l := by
  have hs := spans_spec l [] (by simp)
  have : runs l = (l.foldl spanStep []).map fun (lo, hi) =>
      if lo == hi then (⟨some lo, some hi⟩ : Range)
      else ⟨if lo == 0 then none else some lo, if hi == perRank then none else some hi⟩ := rfl
  have hv' : v ∈ l ↔ Covers (l.foldl spanStep []) v := by rw [hs.2]; simp [Covers]
  rw [this, hv']
  simp only [Covers, List.any_map, List.any_eq_true, Function.comp]
  apply exists_congr; intro s
  apply and_congr_right; intro hm
  have hle := hs.1 s hm
  obtain ⟨lo, hi⟩ := s
  simp only at hle ⊢
  have hp : perRank = 4 := rfl
  rw [hp] at hv ⊢
  by_cases e : lo = hi
  · subst e; simp [Range.contains]
  · have : (lo == hi) = false := by simp [e]
    rw [this]
    simp only [Bool.false_eq_true, ↓reduceIte, Range.contains]
    by_cases h0 : lo = 0 <;> by_cases h4 : hi = 4 <;> simp [h0, h4] <;> omega


/-- Count `own` qualifies whatever else it holds. -/
def isPure (p : Bounds) (ca : Bool) (want : Range) (own : Nat) : Bool :=
  !(yesAt p ca want own).isEmpty && (noAt p ca want own).isEmpty

/-- Count `own` is never dealt opposite what partner can hold. -/
def isNever (p : Bounds) (ca : Bool) (want : Range) (own : Nat) : Bool :=
  (yesAt p ca want own).isEmpty && (noAt p ca want own).isEmpty

theorem termsAt_nil (p : Bounds) (ca : Bool) (want : Range) (own : Nat)
    (h : (yesAt p ca want own).isEmpty || (noAt p ca want own).isEmpty) : termsAt p ca want own = [] := by
  unfold termsAt; simp only [h, ↓reduceIte]

theorem countStep_mk (p : Bounds) (ca : Bool) (want : Range) (pu ne : List Nat) (te : List Term) (own : Nat) :
    countStep p ca want (pu, ne, te) own =
      if (yesAt p ca want own).isEmpty && (noAt p ca want own).isEmpty then (pu, ne ++ [own], te)
      else if (noAt p ca want own).isEmpty then (pu ++ [own], ne, te)
      else (pu, ne, te ++ termsAt p ca want own) := rfl

theorem count_fold (p : Bounds) (ca : Bool) (want : Range) (l : List Nat) (pu ne : List Nat) (te : List Term) :
    l.foldl (countStep p ca want) (pu, ne, te) =
      (pu ++ l.filter (isPure p ca want), ne ++ l.filter (isNever p ca want), te ++ l.flatMap (termsAt p ca want)) := by
  induction l generalizing pu ne te with
  | nil => simp
  | cons own l ih =>
    rw [List.foldl_cons, countStep_mk]
    by_cases hy : (yesAt p ca want own).isEmpty <;> by_cases hn : (noAt p ca want own).isEmpty <;>
      simp only [hy, hn, Bool.and_true, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte] <;> rw [ih] <;>
      simp [isPure, isNever, hy, hn, List.flatMap_cons, termsAt_nil, List.append_assoc]

/-- What a class some hand has holds: at most four aces and four kings, at
most `qjHcp` in queens and jacks, its HCP at least its aces' and kings'. -/
def Dealt (c : HandClass) : Prop :=
  c.aces ≤ perRank ∧ c.kings ≤ perRank ∧ c.queensJacks ≤ qjHcp ∧
    Rank.ace.hcp * c.aces + Rank.king.hcp * c.kings ≤ c.hcp

/-- The count of the honour counted. -/
def ownOf (ca : Bool) (c : HandClass) : Nat := (whichOf ca).measure c
/-- The count of the other honour. -/
def othOf (ca : Bool) (c : HandClass) : Nat := (otherOf ca).measure c

theorem splitOf_class (ca : Bool) (c : HandClass) : splitOf ca (ownOf ca c) (othOf ca c) = (c.aces, c.kings) := by
  cases ca <;> rfl

theorem ownOf_le {ca : Bool} {c : HandClass} (hc : Dealt c) : ownOf ca c ≤ perRank := by
  cases ca; exact hc.2.1; exact hc.1

theorem othOf_le {ca : Bool} {c : HandClass} (hc : Dealt c) : othOf ca c ≤ perRank := by
  cases ca; exact hc.1; exact hc.2.1

theorem hcpAt_class {ca : Bool} {c : HandClass} (hc : Dealt c) :
    hcpAt ca (ownOf ca c) (othOf ca c) c.queensJacks = c.hcp := by
  unfold hcpAt
  rw [splitOf_class]
  have := hc.2.2.2
  simp only [HandClass.queensJacks] at *
  omega

/-- Two holdings alike but for queens and jacks differ in HCP. -/
theorem hcpAt_inj {ca : Bool} {own oth q q' : Nat} (h : hcpAt ca own oth q = hcpAt ca own oth q') : q = q' := by
  unfold hcpAt at h; split at h; omega

theorem cell_mem {p : Bounds} {ca : Bool} {want : Range} {c : HandClass} (hc : Dealt c) :
    (othOf ca c, c.queensJacks, verdictOf p ca want c) ∈ cellsAt p ca want (ownOf ca c) := by
  unfold cellsAt
  rw [List.mem_flatMap]
  refine ⟨othOf ca c, List.mem_range.mpr (Nat.lt_succ_of_le (othOf_le hc)), ?_⟩
  rw [List.mem_map]
  refine ⟨c.queensJacks, List.mem_range.mpr (Nat.lt_succ_of_le hc.2.2.1), ?_⟩
  rw [splitOf_class]; rfl

theorem mem_yes {p : Bounds} {ca : Bool} {want : Range} {c : HandClass} (hc : Dealt c)
    (hv : verdictOf p ca want c = some true) : (othOf ca c, c.queensJacks) ∈ yesAt p ca want (ownOf ca c) := by
  unfold yesAt
  rw [List.mem_filterMap]
  exact ⟨_, cell_mem hc, by simp [hv]⟩

theorem mem_no {p : Bounds} {ca : Bool} {want : Range} {c : HandClass} (hc : Dealt c)
    (hv : verdictOf p ca want c = some false) : (othOf ca c, c.queensJacks) ∈ noAt p ca want (ownOf ca c) := by
  unfold noAt
  rw [List.mem_filterMap]
  exact ⟨_, cell_mem hc, by simp [hv]⟩

theorem of_mem_yes {p : Bounds} {ca : Bool} {want : Range} {own o q : Nat} (h : (o, q) ∈ yesAt p ca want own) :
    verdict p ca want (splitOf ca own o).1 (splitOf ca own o).2 q = some true := by
  unfold yesAt cellsAt at h
  simp only [List.mem_filterMap, List.mem_flatMap, List.mem_map, List.mem_range] at h
  obtain ⟨⟨o', q', v⟩, ⟨o'', _, q'', _, he⟩, hv⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  split at hv
  · rename_i hvt; simp only [Option.some.injEq, Prod.mk.injEq] at hv; obtain ⟨rfl, rfl⟩ := hv
    simpa using hvt
  · cases hv

theorem of_mem_no {p : Bounds} {ca : Bool} {want : Range} {own o q : Nat} (h : (o, q) ∈ noAt p ca want own) :
    verdict p ca want (splitOf ca own o).1 (splitOf ca own o).2 q = some false := by
  unfold noAt cellsAt at h
  simp only [List.mem_filterMap, List.mem_flatMap, List.mem_map, List.mem_range] at h
  obtain ⟨⟨o', q', v⟩, ⟨o'', _, q'', _, he⟩, hv⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  split at hv
  · rename_i hvt; simp only [Option.some.injEq, Prod.mk.injEq] at hv; obtain ⟨rfl, rfl⟩ := hv
    simpa using hvt
  · cases hv


theorem foldl_min_le (l : List Nat) (a : Nat) : l.foldl Min.min a ≤ a ∧ ∀ x ∈ l, l.foldl Min.min a ≤ x := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (Min.min a b)
    refine ⟨Nat.le_trans h1 (Nat.min_le_left _ _), fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_trans h1 (Nat.min_le_right _ _)
    · exact h2 x hx

theorem le_foldl_max (l : List Nat) (a : Nat) : a ≤ l.foldl Max.max a ∧ ∀ x ∈ l, x ≤ l.foldl Max.max a := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (Max.max a b)
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_trans (Nat.le_max_right _ _) h1
    · exact h2 x hx

/-- Every value of a list lies between its least and greatest, as `count`
finds them. -/
theorem between_of_mem {l : List Nat} {x : Nat} (hx : x ∈ l) :
    l.foldl Min.min l.head! ≤ x ∧ x ≤ l.foldl Max.max l.head! :=
  ⟨(foldl_min_le l _).2 x hx, (le_foldl_max l _).2 x hx⟩

theorem openRange_contains (lo hi v : Nat) : (openRange lo hi).contains v = (decide (lo ≤ v) && decide (v ≤ hi)) := by
  unfold openRange Range.contains
  by_cases h : lo = 0
  · subst h; simp
  · have : (lo == 0) = false := by simp [h]
    simp [this]

theorem exactly_holds (m : Metric) (n : Nat) (c : HandClass) : (exactly m n).holds c = (m.measure c == n) := by
  unfold exactly Bound.holds Range.contains
  apply Bool.eq_iff_iff.mpr; simp; omega

theorem term_holds (bs : List Bound) (c : HandClass) : ({ bounds := bs } : Term).holds c = bs.all (·.holds c) := by
  simp [Term.holds]

theorem addTo_mem {B : List (Option Range × List Nat)} {k : Option Range} {o : Nat} {g' : Option Range × List Nat}
    (h : g' ∈ addTo B k o) : ∃ g, (g ∈ B ∨ g = (k, [])) ∧ g'.1 = g.1 ∧ ∀ x ∈ g'.2, x ∈ g.2 ∨ (x = o ∧ g.1 = k) := by
  unfold addTo at h
  split at h
  · rw [List.mem_map] at h
    obtain ⟨⟨k', os⟩, hg, he⟩ := h
    simp only at he
    refine ⟨(k', os), Or.inl hg, ?_, ?_⟩
    · split at he <;> (subst he; rfl)
    · intro x hx
      split at he
      · rename_i hk; subst he
        rcases List.mem_append.mp hx with hx | hx
        · exact Or.inl hx
        · exact Or.inr ⟨List.mem_singleton.mp hx, by simpa using hk⟩
      · subst he; exact Or.inl hx
  · rcases List.mem_append.mp h with h | h
    · exact ⟨g', Or.inl h, rfl, fun x hx => Or.inl hx⟩
    · rw [List.mem_singleton] at h; subst h
      exact ⟨(k, []), Or.inr rfl, rfl, fun x hx => Or.inr ⟨List.mem_singleton.mp hx, rfl⟩⟩

theorem addTo_keep {B : List (Option Range × List Nat)} {k : Option Range} {o : Nat} {g : Option Range × List Nat}
    (h : g ∈ B) : ∃ g' ∈ addTo B k o, g'.1 = g.1 ∧ ∀ x ∈ g.2, x ∈ g'.2 := by
  unfold addTo
  split
  · obtain ⟨k', os⟩ := g
    refine ⟨if k' == k then (k', os ++ [o]) else (k', os), List.mem_map.mpr ⟨(k', os), h, rfl⟩, ?_, ?_⟩
    · split <;> rfl
    · intro x hx; split
      · exact List.mem_append_left _ hx
      · exact hx
  · exact ⟨g, List.mem_append_left _ h, rfl, fun x hx => hx⟩

theorem addTo_new (B : List (Option Range × List Nat)) (k : Option Range) (o : Nat) :
    ∃ g' ∈ addTo B k o, g'.1 = k ∧ o ∈ g'.2 := by
  unfold addTo
  split
  · rename_i h
    obtain ⟨⟨k', os⟩, hg, hk⟩ := List.any_eq_true.mp h
    simp only [beq_iff_eq] at hk; subst hk
    refine ⟨(k', os ++ [o]), List.mem_map.mpr ⟨(k', os), hg, by simp⟩, rfl, by simp⟩
  · exact ⟨(k, [o]), List.mem_append_right _ (List.mem_singleton_self _), rfl, List.mem_singleton_self _⟩

/-- Some holding that does not qualify lies within the HCP of those that do. -/
def overlapOf (p : Bounds) (ca : Bool) (want : Range) (own oth : Nat) : Bool :=
  let y := yOf p ca want own oth
  (nOf p ca want own oth).any fun h => y.foldl Min.min y.head! ≤ h && h ≤ y.foldl Max.max y.head!

/-- The HCP bound of the group `oth` joins; none when it joins none. -/
def keyOf (p : Bounds) (ca : Bool) (want : Range) (own oth : Nat) : Option (Option Range) :=
  let y := yOf p ca want own oth
  if y.isEmpty then none
  else if (nOf p ca want own oth).isEmpty then some none
  else if !overlapOf p ca want own oth then some (some (openRange (y.foldl Min.min y.head!) (y.foldl Max.max y.head!)))
  else none

/-- The terms of exact HCP for `oth`, where the HCP ranges overlap. -/
def extrasOf (p : Bounds) (ca : Bool) (want : Range) (own oth : Nat) : List Term :=
  if !(yOf p ca want own oth).isEmpty && !(nOf p ca want own oth).isEmpty && overlapOf p ca want own oth then
    (yOf p ca want own oth).map fun (h : Nat) =>
      { bounds := [⟨.hcp, ⟨some (h : Int), some (h : Int)⟩⟩, exactly (whichOf ca) own, exactly (otherOf ca) oth] }
  else []

theorem extrasOf_of_key {p : Bounds} {ca : Bool} {want : Range} {own o : Nat} {k : Option Range}
    (h : keyOf p ca want own o = some k) : extrasOf p ca want own o = [] := by
  unfold keyOf at h; unfold extrasOf
  by_cases hy : (yOf p ca want own o).isEmpty
  · simp [hy]
  · by_cases hn : (nOf p ca want own o).isEmpty
    · simp [hn]
    · simp only [hy, hn, ↓reduceIte, Bool.false_eq_true] at h
      split at h
      · rename_i ho; simp only [Bool.not_eq_true'] at ho; simp [ho]
      · cases h

theorem othStep_mk (p : Bounds) (ca : Bool) (want : Range) (own : Nat) (B : List (Option Range × List Nat))
    (E : List Term) (o : Nat) :
    othStep p ca want own (B, E) o = match keyOf p ca want own o with
      | some k => (addTo B k o, E)
      | none => (B, E ++ extrasOf p ca want own o) := by
  unfold othStep keyOf extrasOf overlapOf
  simp only
  generalize yOf p ca want own o = y
  generalize nOf p ca want own o = n
  by_cases hy : y.isEmpty <;> by_cases hn : n.isEmpty <;> simp only [hy, hn, ↓reduceIte, Bool.not_true,
    Bool.not_false, Bool.false_and, Bool.true_and, Bool.false_eq_true, List.append_nil]
  split <;> simp_all

/-- What `count`'s inner pass over `O` has built: the groups hold exactly the
counts whose key is theirs, and the extra terms are those of each count. -/
def Built (p : Bounds) (ca : Bool) (want : Range) (own : Nat) (O : List Nat)
    (B : List (Option Range × List Nat)) (E : List Term) : Prop :=
  (∀ g ∈ B, ∀ o ∈ g.2, o ∈ O ∧ keyOf p ca want own o = some g.1) ∧
  (∀ o ∈ O, ∀ k, keyOf p ca want own o = some k → ∃ g ∈ B, g.1 = k ∧ o ∈ g.2) ∧
  E = O.flatMap (extrasOf p ca want own)

theorem othStep_one (p : Bounds) (ca : Bool) (want : Range) (own : Nat) (O : List Nat)
    (B : List (Option Range × List Nat)) (E : List Term) (o : Nat) (hb : Built p ca want own O B E) :
    Built p ca want own (O ++ [o]) (othStep p ca want own (B, E) o).1 (othStep p ca want own (B, E) o).2 := by
    obtain ⟨h1, h2, h3⟩ := hb
    rw [othStep_mk]
    cases hk : keyOf p ca want own o with
    | some k =>
      refine ⟨fun g' hg' x hx => ?_, fun x hx k' hk' => ?_, ?_⟩
      · obtain ⟨g, hg | rfl, he, hsub⟩ := addTo_mem hg'
        · rcases hsub x hx with hx' | ⟨rfl, hgk⟩
          · obtain ⟨hxO, hxk⟩ := h1 g hg x hx'
            exact ⟨List.mem_append_left _ hxO, he ▸ hxk⟩
          · exact ⟨List.mem_append_right _ (List.mem_singleton_self _), by rw [he, hgk, hk]⟩
        · rcases hsub x hx with hx' | ⟨rfl, _⟩
          · cases hx'
          · exact ⟨List.mem_append_right _ (List.mem_singleton_self _), by rw [he, hk]⟩
      · rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨g, hg, hgk, hxg⟩ := h2 x hx k' hk'
          obtain ⟨g', hg', he, hsub⟩ := addTo_keep (k := k) (o := o) hg
          exact ⟨g', hg', he.trans hgk, hsub x hxg⟩
        · rw [List.mem_singleton] at hx; subst hx
          rw [hk] at hk'; cases hk'
          exact addTo_new B k x
      · rw [List.flatMap_append, h3]
        simp [extrasOf_of_key hk]
    | none =>
      refine ⟨fun g hg x hx => ?_, fun x hx k' hk' => ?_, ?_⟩
      · obtain ⟨hxO, hxk⟩ := h1 g hg x hx
        exact ⟨List.mem_append_left _ hxO, hxk⟩
      · rcases List.mem_append.mp hx with hx | hx
        · exact h2 x hx k' hk'
        · rw [List.mem_singleton] at hx; subst hx; rw [hk] at hk'; cases hk'
      · rw [List.flatMap_append, h3]; simp

theorem othStep_fold (p : Bounds) (ca : Bool) (want : Range) (own : Nat) (O P : List Nat)
    (B : List (Option Range × List Nat)) (E : List Term) (hb : Built p ca want own P B E) :
    Built p ca want own (P ++ O) (O.foldl (othStep p ca want own) (B, E)).1
      (O.foldl (othStep p ca want own) (B, E)).2 := by
  induction O generalizing P B E with
  | nil => simpa using hb
  | cons o O ih =>
    rw [List.foldl_cons, show P ++ o :: O = (P ++ [o]) ++ O by simp]
    exact ih _ _ _ (othStep_one p ca want own P B E o hb)

theorem othStep_built (p : Bounds) (ca : Bool) (want : Range) (own : Nat) (O : List Nat) :
    Built p ca want own O (O.foldl (othStep p ca want own) ([], [])).1
      (O.foldl (othStep p ca want own) ([], [])).2 := by
  simpa using othStep_fold p ca want own O [] [] [] ⟨by simp, by simp, rfl⟩


theorem mem_yOf {p : Bounds} {ca : Bool} {want : Range} {own o h : Nat} :
    h ∈ yOf p ca want own o ↔ ∃ q, q ≤ qjHcp ∧
      verdict p ca want (splitOf ca own o).1 (splitOf ca own o).2 q = some true ∧ hcpAt ca own o q = h := by
  unfold yOf
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨q, hq, he⟩
    split at he
    · rename_i hv; exact ⟨q, by omega, by simpa using hv, by simpa using he⟩
    · cases he
  · rintro ⟨q, hq, hv, rfl⟩
    exact ⟨q, by omega, by simp [hv]⟩

theorem mem_nOf {p : Bounds} {ca : Bool} {want : Range} {own o h : Nat} :
    h ∈ nOf p ca want own o ↔ ∃ q, q ≤ qjHcp ∧
      verdict p ca want (splitOf ca own o).1 (splitOf ca own o).2 q = some false ∧ hcpAt ca own o q = h := by
  unfold nOf
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨q, hq, he⟩
    split at he
    · rename_i hv; exact ⟨q, by omega, by simpa using hv, by simpa using he⟩
    · cases he
  · rintro ⟨q, hq, hv, rfl⟩
    exact ⟨q, by omega, by simp [hv]⟩

theorem whichOf_measure (ca : Bool) (c : HandClass) : (whichOf ca).measure c = ownOf ca c := rfl
theorem otherOf_measure (ca : Bool) (c : HandClass) : (otherOf ca).measure c = othOf ca c := rfl

theorem hcp_bound_holds (h : Nat) (c : HandClass) :
    (⟨.hcp, ⟨some (h : Int), some (h : Int)⟩⟩ : Bound).holds c = (c.hcp == h) := by
  unfold Bound.holds Range.contains
  apply Bool.eq_iff_iff.mpr; simp [Metric.measure]; omega

/-- An extra term holds for a class exactly when the class has its counts and
its HCP. -/
theorem extras_holds (p : Bounds) (ca : Bool) (want : Range) (own : Nat) (O : List Nat) (c : HandClass) :
    (O.flatMap (extrasOf p ca want own)).any (·.holds c) = true ↔
      ownOf ca c = own ∧ othOf ca c ∈ O ∧ extrasOf p ca want own (othOf ca c) ≠ [] ∧
        c.hcp ∈ yOf p ca want own (othOf ca c) := by
  simp only [List.any_flatMap, List.any_eq_true]
  constructor
  · rintro ⟨o, hO, t, ht, hh⟩
    have hne : extrasOf p ca want own o ≠ [] := List.ne_nil_of_mem ht
    unfold extrasOf at ht
    split at ht
    · rw [List.mem_map] at ht
      obtain ⟨h, hy, rfl⟩ := ht
      simp only [term_holds, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, hcp_bound_holds,
        exactly_holds, beq_iff_eq, whichOf_measure, otherOf_measure] at hh
      refine ⟨by omega, by rw [show othOf ca c = o by omega]; exact hO, by rw [show othOf ca c = o by omega]; exact hne, ?_⟩
      rw [show othOf ca c = o by omega, show c.hcp = h by omega]; exact hy
    · cases ht
  · rintro ⟨hown, hO, hne, hy⟩
    refine ⟨othOf ca c, hO, ?_⟩
    unfold extrasOf at hne ⊢
    split
    · refine ⟨_, List.mem_map.mpr ⟨c.hcp, hy, rfl⟩, ?_⟩
      simp [term_holds, hcp_bound_holds, exactly_holds, whichOf_measure, otherOf_measure, hown]
    · rename_i hc; simp only [hc, Bool.false_eq_true, ↓reduceIte] at hne; exact absurd rfl hne

/-- A group's terms hold for a class exactly when it has the count `own`, its
count of the other honour is in the group, and its HCP is in the group's bound. -/
theorem groupTerms_holds (ca : Bool) (own : Nat) (g : Option Range × List Nat) {c : HandClass} (hc : Dealt c) :
    (groupTerms ca own g).any (·.holds c) = true ↔
      ownOf ca c = own ∧ othOf ca c ∈ g.2 ∧ (g.1 = none ∨ ∃ r, g.1 = some r ∧ r.contains c.hcp = true) := by
  unfold groupTerms
  rw [List.any_map]
  have hrun : ∀ run : Range, (Bound.mk (otherOf ca) run).holds c = run.contains (othOf ca c) := fun _ => rfl
  obtain ⟨k, os⟩ := g
  cases k with
  | none =>
    simp only [List.any_eq_true, Function.comp_apply, Term.holds, List.all_cons, List.all_nil, Bool.and_true,
      exactly_holds, whichOf_measure, hrun, Bool.and_eq_true, beq_iff_eq, true_or, and_true]
    constructor
    · rintro ⟨r, hr, h1, h2⟩
      exact ⟨h1, (runs_contains os (othOf_le hc)).mp (List.any_eq_true.mpr ⟨r, hr, h2⟩)⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨r, hr, h⟩ := List.any_eq_true.mp ((runs_contains os (othOf_le hc)).mpr h2)
      exact ⟨r, hr, h1, h⟩
  | some rg =>
    have hh : (Bound.mk .hcp rg).holds c = rg.contains c.hcp := rfl
    simp only [List.any_eq_true, Function.comp_apply, Term.holds, List.all_cons, List.all_nil, Bool.and_true,
      exactly_holds, whichOf_measure, hrun, hh, Bool.and_eq_true, beq_iff_eq, reduceCtorEq, false_or,
      Option.some.injEq, exists_eq_left']
    constructor
    · rintro ⟨r, hr, h0, h1, h2⟩
      exact ⟨h1, (runs_contains os (othOf_le hc)).mp (List.any_eq_true.mpr ⟨r, hr, h2⟩), h0⟩
    · rintro ⟨h1, h2, h0⟩
      obtain ⟨r, hr, h⟩ := List.any_eq_true.mp ((runs_contains os (othOf_le hc)).mpr h2)
      exact ⟨r, hr, h0, h1, h⟩

theorem keyOf_some_none {p : Bounds} {ca : Bool} {want : Range} {own o : Nat}
    (hy : yOf p ca want own o ≠ []) (hn : nOf p ca want own o = []) : keyOf p ca want own o = some none := by
  unfold keyOf; simp [hy, hn]

theorem verdict_class (p : Bounds) (ca : Bool) (want : Range) (c : HandClass) :
    verdict p ca want (splitOf ca (ownOf ca c) (othOf ca c)).1 (splitOf ca (ownOf ca c) (othOf ca c)).2
      c.queensJacks = verdictOf p ca want c := by
  rw [splitOf_class]; rfl

theorem hcp_mem_yOf {p : Bounds} {ca : Bool} {want : Range} {c : HandClass} (hc : Dealt c)
    (hv : verdictOf p ca want c = some true) : c.hcp ∈ yOf p ca want (ownOf ca c) (othOf ca c) :=
  mem_yOf.mpr ⟨c.queensJacks, hc.2.2.1, by rw [verdict_class, hv], hcpAt_class hc⟩

theorem hcp_mem_nOf {p : Bounds} {ca : Bool} {want : Range} {c : HandClass} (hc : Dealt c)
    (hv : verdictOf p ca want c = some false) : c.hcp ∈ nOf p ca want (ownOf ca c) (othOf ca c) :=
  mem_nOf.mpr ⟨c.queensJacks, hc.2.2.1, by rw [verdict_class, hv], hcpAt_class hc⟩

theorem hcp_not_mem_yOf {p : Bounds} {ca : Bool} {want : Range} {c : HandClass} (hc : Dealt c)
    (hv : verdictOf p ca want c = some false) : c.hcp ∉ yOf p ca want (ownOf ca c) (othOf ca c) := by
  intro h
  obtain ⟨q, _, hq, he⟩ := mem_yOf.mp h
  rw [← hcpAt_class hc] at he
  have := hcpAt_inj he; subst this
  rw [verdict_class, hv] at hq; cases hq

/-- The groups and extra terms hold for a class with the count `own` exactly
as its count of the other honour's key and extra terms say. -/
theorem split_holds {p : Bounds} {ca : Bool} {want : Range} {c : HandClass} (hc : Dealt c) {b : Bool}
    (hv : verdictOf p ca want c = some b) (B : List (Option Range × List Nat)) (E : List Term)
    (hb : Built p ca want (ownOf ca c) (List.range (perRank + 1)) B E) :
    (E ++ B.flatMap (groupTerms ca (ownOf ca c))).any (·.holds c) = b := by
  obtain ⟨h1, h2, h3⟩ := hb
  have hO : othOf ca c ∈ List.range (perRank + 1) := List.mem_range.mpr (Nat.lt_succ_of_le (othOf_le hc))
  have hgroups : (B.flatMap (groupTerms ca (ownOf ca c))).any (·.holds c) = true ↔
      ∃ k, keyOf p ca want (ownOf ca c) (othOf ca c) = some k ∧ (k = none ∨ ∃ r, k = some r ∧ r.contains c.hcp = true) := by
    rw [List.any_flatMap, List.any_eq_true]
    constructor
    · rintro ⟨g, hg, hh⟩
      obtain ⟨_, hog, hk⟩ := (groupTerms_holds ca _ g hc).mp hh
      exact ⟨g.1, (h1 g hg _ hog).2, hk⟩
    · rintro ⟨k, hk, hr⟩
      obtain ⟨g, hg, rfl, hog⟩ := h2 _ hO k hk
      exact ⟨g, hg, (groupTerms_holds ca _ g hc).mpr ⟨rfl, hog, hr⟩⟩
  rw [List.any_append, h3]
  generalize hy : yOf p ca want (ownOf ca c) (othOf ca c) = y at *
  cases b with
  | true =>
    have hmem := hcp_mem_yOf hc hv
    rw [hy] at hmem
    rw [Bool.or_eq_true]
    by_cases hn : nOf p ca want (ownOf ca c) (othOf ca c) = []
    · right; exact hgroups.mpr ⟨none, keyOf_some_none (by rw [hy]; exact List.ne_nil_of_mem hmem) hn, Or.inl rfl⟩
    · by_cases ho : overlapOf p ca want (ownOf ca c) (othOf ca c) = true
      · left
        refine (extras_holds p ca want _ _ c).mpr ⟨rfl, hO, ?_, by rw [hy]; exact hmem⟩
        unfold extrasOf; rw [hy]
        simp [List.ne_nil_of_mem hmem, hn, ho]
      · right
        refine hgroups.mpr ⟨some (openRange (y.foldl Min.min y.head!) (y.foldl Max.max y.head!)), ?_,
          Or.inr ⟨_, rfl, ?_⟩⟩
        · unfold keyOf; rw [hy]; simp [List.ne_nil_of_mem hmem, hn, ho]
        · rw [openRange_contains]; simp [between_of_mem hmem]
  | false =>
    have hmem := hcp_mem_nOf hc hv
    have hny := hcp_not_mem_yOf hc hv
    rw [hy] at hny
    apply Bool.eq_false_iff.mpr
    rw [ne_eq, Bool.or_eq_true, not_or]
    constructor
    · intro he
      obtain ⟨_, _, _, hy'⟩ := (extras_holds p ca want _ _ c).mp he
      rw [hy] at hy'; exact hny hy'
    · intro hg
      obtain ⟨k, hk, hr⟩ := hgroups.mp hg
      unfold keyOf at hk; rw [hy] at hk
      have hn : nOf p ca want (ownOf ca c) (othOf ca c) ≠ [] := List.ne_nil_of_mem hmem
      by_cases hye : y = []
      · simp [hye] at hk
      · simp only [List.isEmpty_iff, hye, hn, ↓reduceIte] at hk
        split at hk
        · rename_i ho
          simp only [Option.some.injEq] at hk; subst hk
          rcases hr with hr | ⟨r, hr, hc'⟩
          · cases hr
          · simp only [Option.some.injEq] at hr; subst hr
            rw [openRange_contains] at hc'
            unfold overlapOf at ho; rw [hy] at ho
            simp only [Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq] at ho
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
            exact ho _ hmem hc'
        · cases hk

theorem hcp_term_holds (r : Range) (c : HandClass) : (Bound.mk .hcp r).holds c = r.contains c.hcp := rfl

/-- The terms for a count of the honour hold only for classes with that count. -/
theorem termsAt_other {p : Bounds} {ca : Bool} {want : Range} {c : HandClass} (hc : Dealt c) {own : Nat}
    (ho : own ≠ ownOf ca c) : (termsAt p ca want own).any (·.holds c) = false := by
  unfold termsAt
  simp only
  split
  · rfl
  · split
    · simp [Term.holds, exactly_holds, whichOf_measure, Ne.symm ho]
    · generalize hf : (List.range (perRank + 1)).foldl (othStep p ca want own) ([], []) = r
      have hb := othStep_built p ca want own (List.range (perRank + 1))
      rw [hf] at hb
      obtain ⟨B, E⟩ := r
      obtain ⟨_, _, h3⟩ := hb
      simp only at h3
      apply Bool.eq_false_iff.mpr
      rw [ne_eq, List.any_append, Bool.or_eq_true, not_or]
      constructor
      · intro he; rw [h3] at he; exact ho ((extras_holds p ca want own _ c).mp he).1.symm
      · intro hg
        rw [List.any_flatMap, List.any_eq_true] at hg
        obtain ⟨g, _, hh⟩ := hg
        exact ho ((groupTerms_holds ca own g hc).mp hh).1.symm

/-- The terms for a class's own count hold for it exactly as its verdict says,
where that count has holdings that qualify and holdings that do not. -/
theorem termsAt_own {p : Bounds} {ca : Bool} {want : Range} {c : HandClass} (hc : Dealt c) {b : Bool}
    (hv : verdictOf p ca want c = some b) (hy : (yesAt p ca want (ownOf ca c)).isEmpty = false)
    (hn : (noAt p ca want (ownOf ca c)).isEmpty = false) :
    (termsAt p ca want (ownOf ca c)).any (·.holds c) = b := by
  unfold termsAt
  simp only [hy, hn, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i hno
    simp only [List.any_cons, List.any_nil, Bool.or_false, Term.holds, List.all_cons, List.all_nil,
      Bool.and_true, hcp_term_holds, exactly_holds, whichOf_measure, beq_self_eq_true, openRange_contains]
    simp only [Bool.not_eq_true', List.any_eq_false] at hno
    generalize hyh : (yesAt p ca want (ownOf ca c)).map (fun x => hcpAt ca (ownOf ca c) x.1 x.2) = yh at *
    cases b with
    | true =>
      have hm : c.hcp ∈ yh := by
        rw [← hyh, List.mem_map]
        exact ⟨_, mem_yes hc hv, hcpAt_class hc⟩
      simp [between_of_mem hm]
    | false =>
      have := hno _ (mem_no hc hv)
      simp only [hcpAt_class hc] at this
      simpa using this
  · generalize hf : (List.range (perRank + 1)).foldl (othStep p ca want (ownOf ca c)) ([], []) = r
    have hb := othStep_built p ca want (ownOf ca c) (List.range (perRank + 1))
    rw [hf] at hb
    obtain ⟨B, E⟩ := r
    exact split_holds hc hv B E hb

theorem mem_foldl_join {P : List Nat → Nat → Bool} (l init : List Nat) {x : Nat}
    (h : x ∈ l.foldl (fun j n => if P j n then j ++ [n] else j) init) : x ∈ init ∨ x ∈ l := by
  induction l generalizing init with
  | nil => exact Or.inl h
  | cons n l ih =>
    rw [List.foldl_cons] at h
    rcases ih _ h with h | h
    · split at h
      · rcases List.mem_append.mp h with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp h)))
      · exact Or.inl h
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem foldl_join_mem {P : List Nat → Nat → Bool} (l init : List Nat) {x : Nat} (h : x ∈ init) :
    x ∈ l.foldl (fun j n => if P j n then j ++ [n] else j) init := by
  induction l generalizing init with
  | nil => exact h
  | cons n l ih =>
    rw [List.foldl_cons]; apply ih; split
    · exact List.mem_append_left _ h
    · exact h

/-- Every class some hand has holds what `Dealt` says. -/
theorem classes_dealt : HandClass.all.all (fun c => decide (c.aces ≤ perRank) && decide (c.kings ≤ perRank) &&
    decide (c.queensJacks ≤ qjHcp) && decide (Rank.ace.hcp * c.aces + Rank.king.hcp * c.kings ≤ c.hcp)) = true := by
  native_decide

theorem dealt {c : HandClass} (h : c ∈ HandClass.all) : Dealt c := by
  have := Array.all_eq_true_iff_forall_mem.mp classes_dealt c h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩

/-- `count` holds for every class some hand has exactly as its verdict says,
wherever partner can hold something opposite it. -/
theorem holds_ite (T : List Term) (c : HandClass) :
    (if T.isEmpty then Constraint.never else (⟨T⟩ : Constraint)).holds c = T.any (·.holds c) := by
  split
  · rename_i h; rw [List.isEmpty_iff] at h; subst h; rfl
  · rfl

theorem count_holds (p : Bounds) (ca : Bool) (want : Range) {c : HandClass} (hcl : c ∈ HandClass.all) {b : Bool}
    (hv : verdictOf p ca want c = some b) : (count p ca want).holds c = b := by
  have hc := dealt hcl
  have hown := ownOf_le (ca := ca) hc
  unfold count
  rw [count_fold]
  simp only [List.nil_append]
  generalize hj : List.foldl _ (List.foldl _ (List.filter (isPure p ca want) (List.range (perRank + 1)))
    (List.filter (isNever p ca want) (List.range (perRank + 1)))) _ = joined
  have hsub : ∀ x ∈ joined, isPure p ca want x = true ∨ isNever p ca want x = true := by
    intro x hx; rw [← hj] at hx
    rcases mem_foldl_join _ _ hx with hx | hx
    · rcases mem_foldl_join _ _ hx with hx | hx
      · exact Or.inl (List.mem_filter.mp hx).2
      · exact Or.inr (List.mem_filter.mp hx).2
    · exact Or.inr (List.mem_filter.mp (List.mem_reverse.mp hx)).2
  have hpure : isPure p ca want (ownOf ca c) = true → ownOf ca c ∈ joined := by
    intro h; rw [← hj]
    exact foldl_join_mem _ _ (foldl_join_mem _ _ (List.mem_filter.mpr
      ⟨List.mem_range.mpr (Nat.lt_succ_of_le hown), h⟩))
  have hruns : (List.map (fun r => ({ bounds := [{ metric := whichOf ca, range := r }] } : Term))
      (runs (List.filter joined.contains (List.range (perRank + 1))))).any (·.holds c) = true ↔
      ownOf ca c ∈ joined := by
    rw [List.any_map]
    have : ((fun t : Term => t.holds c) ∘ fun r => ({ bounds := [{ metric := whichOf ca, range := r }] } : Term)) =
        fun r => r.contains (ownOf ca c) := by
      funext r; simp [Term.holds]; rfl
    rw [this, runs_contains _ hown, List.mem_filter]
    simp [List.mem_range, Nat.lt_succ_of_le hown]
  have hsplit : (List.flatMap (termsAt p ca want) (List.range (perRank + 1))).any (·.holds c) =
      (termsAt p ca want (ownOf ca c)).any (·.holds c) := by
    apply Bool.eq_iff_iff.mpr
    rw [List.any_flatMap, List.any_eq_true]
    constructor
    · rintro ⟨x, _, hx⟩
      by_cases he : x = ownOf ca c
      · subst he; exact hx
      · rw [termsAt_other hc he] at hx; cases hx
    · intro h; exact ⟨_, List.mem_range.mpr (Nat.lt_succ_of_le hown), h⟩
  rw [holds_ite, List.any_append, hsplit]
  cases b with
  | true =>
    have hye : (yesAt p ca want (ownOf ca c)).isEmpty = false :=
      List.isEmpty_eq_false_iff_exists_mem.mpr ⟨_, mem_yes hc hv⟩
    by_cases hne : (noAt p ca want (ownOf ca c)).isEmpty = true
    · have : ownOf ca c ∈ joined := hpure (by simp [isPure, hye, hne])
      rw [(hruns.mpr this)]; rfl
    · rw [termsAt_own hc hv hye (by simpa using hne)]; simp
  | false =>
    have hne : (noAt p ca want (ownOf ca c)).isEmpty = false :=
      List.isEmpty_eq_false_iff_exists_mem.mpr ⟨_, mem_no hc hv⟩
    have hr : (List.map (fun r => ({ bounds := [{ metric := whichOf ca, range := r }] } : Term))
        (runs (List.filter joined.contains (List.range (perRank + 1))))).any (·.holds c) = false := by
      apply Bool.eq_false_iff.mpr; intro h
      rcases hsub _ (hruns.mp h) with h | h <;> simp [isPure, isNever, hne] at h
    rw [hr, Bool.false_or]
    by_cases hye : (yesAt p ca want (ownOf ca c)).isEmpty = true
    · rw [termsAt_nil p ca want _ (by simp [hye])]; rfl
    · exact termsAt_own hc hv (by simpa using hye) hne

/-- `team-aces` resolved holds for every class some hand has exactly as its
verdict says, wherever partner can hold something opposite it. -/
theorem holds_resolve_aces (p : Bounds) (want : Range) {c : HandClass} (hc : c ∈ HandClass.all) {b : Bool}
    (hv : verdictOf p true want c = some b) : (resolve p want .aces).holds c = b :=
  count_holds p true want hc hv

/-- `team-kings`, likewise. -/
theorem holds_resolve_kings (p : Bounds) (want : Range) {c : HandClass} (hc : c ∈ HandClass.all) {b : Bool}
    (hv : verdictOf p false want c = some b) : (resolve p want .kings).holds c = b :=
  count_holds p false want hc hv

end Team
end Bid
