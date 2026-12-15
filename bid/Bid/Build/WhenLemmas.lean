import Bid.Build.When

/-!
`whenOf` proved: the `when` of a constraint admits exactly the hands the
constraint does (`admits_whenOf`, and for a hand `admits_whenOf_hand`),
`When.admits` read as the runtimes' `matches` reads a `when`.

- `termWhen_admits`: a term's `when` admits the hands that meet all its atoms
  (`add_admits`: each atom adds its own test).
- `normalTerms_any`: the terms in normal form admit the hands the constraint
  does (`normalTerm_some`, `normalTerm_none`, `foldlM_some`, `foldlM_none`).
- `dropCovered_any`: leaving out a term a broader one covers keeps them
  (`within_holds`, `kept_above`).
- `factors_any`: where every way to take one case of each choice covers a
  term, the hands meeting a case of every choice are those meeting a term.
-/

namespace Bid.Build
open Bid

theorem meet_some {a b m : Bid.Range} (h : Bid.Build.Range.meet a b = some m) (v : Nat) :
    m.contains v = (a.contains v && b.contains v) := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  rw [Bool.eq_iff_iff]
  revert h
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp only [Bid.Build.Range.meet] <;> (try split) <;>
    intro h <;> (first | cases h | (simp only [Option.some.injEq] at h; subst h)) <;>
    simp [Bid.Range.contains] <;> omega

theorem meet_none {a b : Bid.Range} (h : Bid.Build.Range.meet a b = none) (v : Nat) :
    (a.contains v && b.contains v) = false := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
    simp only [Bid.Build.Range.meet] at h <;> (try split at h) <;> (try cases h) <;>
    simp [Bid.Range.contains] <;> omega

/-- What a quantity with a range counts in a hand of class `c` with its
honours at `p`. -/
def Quantity.value : Quantity → HandClass → Placement → Nat
  | .metric m, c, _ => m.measure c
  | .placed pl, _, p => pl.count p
  | _, _, _ => 0

/-- Does the quantity take a range? -/
def Quantity.isRanged : Quantity → Bool
  | .metric _ | .placed _ => true
  | _ => false

/-- Is each quantity in its range? -/
def rangedHold (l : List (Quantity × Range)) (c : HandClass) (p : Placement) : Bool :=
  l.all fun x => x.2.contains (x.1.value c p)

/-- Each quantity once, each taking a range. -/
def Merged (l : List (Quantity × Range)) : Prop := (l.map (·.1)).Nodup ∧ ∀ y ∈ l, y.1.isRanged = true

theorem lookup_mem {β : Type} : ∀ {l : List (Quantity × β)} {q : Quantity} {r : β}, l.lookup q = some r → (q, r) ∈ l
  | [], _, _, h => by simp at h
  | (k, b) :: l, q, r, h => by
    rw [List.lookup_cons] at h
    by_cases hk : q = k
    · subst hk; simp only [beq_self_eq_true, Option.some.injEq] at h; subst h; exact List.mem_cons_self ..
    · have hb : (q == k) = false := by simp [hk]
      rw [hb] at h; exact List.mem_cons_of_mem _ (lookup_mem h)

theorem lookup_none : ∀ {l : List (Quantity × Range)} {q : Quantity}, l.lookup q = none → q ∉ l.map (·.1)
  | [], _, _ => by simp
  | (k, b) :: l, q, h => by
    rw [List.lookup_cons] at h
    by_cases hk : q = k
    · subst hk; simp at h
    · have hb : (q == k) = false := by simp [hk]
      rw [hb] at h
      simp only [List.map_cons, List.mem_cons, not_or]
      exact ⟨hk, lookup_none h⟩

theorem setRange_fst (q : Quantity) (m : Range) (x : Quantity × Range) : (setRange q m x).1 = x.1 := by
  unfold setRange; split <;> rfl

theorem map_setRange_self {q : Quantity} {m : Range} :
    ∀ {l : List (Quantity × Range)}, q ∉ l.map (·.1) → l.map (setRange q m) = l
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hx : setRange q m x = x := by
      unfold setRange; have : (x.1 == q) = false := by simp [Ne.symm h.1]
      rw [this]; rfl
    rw [List.map_cons, hx, map_setRange_self h.2]

theorem rangedHold_setRange {q : Quantity} {mm held r : Range} {c : HandClass} {p : Placement}
    (hm : ∀ v, mm.contains v = (held.contains v && r.contains v)) :
    ∀ {acc : List (Quantity × Range)}, (acc.map (·.1)).Nodup → (q, held) ∈ acc →
      rangedHold (acc.map (setRange q mm)) c p = (rangedHold acc c p && r.contains (q.value c p))
  | [], _, h => by simp at h
  | (k, h0) :: rest, hnd, hmem => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    by_cases hk : k = q
    · subst hk
      have hh : h0 = held := by
        rcases List.mem_cons.mp hmem with h | h
        · simp only [Prod.mk.injEq] at h; exact h.2.symm
        · exact absurd (List.mem_map_of_mem (f := (·.1)) h) hnd.1
      subst hh
      have hs : setRange k mm (k, h0) = (k, mm) := by simp [setRange]
      simp only [List.map_cons, hs, map_setRange_self hnd.1, rangedHold, List.all_cons, hm]
      cases h0.contains (k.value c p) <;> cases r.contains (k.value c p) <;> simp
    · have hs : setRange q mm (k, h0) = (k, h0) := by
        have : (k == q) = false := by simp [hk]
        simp [setRange, this]
      have hmem' : (q, held) ∈ rest := by
        rcases List.mem_cons.mp hmem with h | h
        · simp only [Prod.mk.injEq] at h; exact absurd h.1.symm hk
        · exact h
      have ih := rangedHold_setRange (c := c) (p := p) hm hnd.2 hmem'
      simp only [rangedHold, List.map_cons, hs, List.all_cons] at ih ⊢
      rw [ih, Bool.and_assoc]

theorem mergeRange_good {acc m : List (Quantity × Range)} {x : Quantity × Range} (ha : Merged acc)
    (hx : x.1.isRanged = true) (h : mergeRange acc x = some m) : Merged m := by
  unfold mergeRange at h
  split at h
  · rename_i hl
    cases h
    refine ⟨?_, fun y hy => ?_⟩
    · rw [List.map_append, List.nodup_append]
      exact ⟨ha.1, by simp, fun a ha' b hb => by
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb; subst hb
        intro he; subst he; exact lookup_none hl ha'⟩
    · rcases List.mem_append.mp hy with hy | hy
      · exact ha.2 y hy
      · simp only [List.mem_singleton] at hy; subst hy; exact hx
  · rename_i held _
    cases hmm : Bid.Build.Range.meet held x.2 <;> rw [hmm] at h <;> simp only [Option.map] at h
    · cases h
    injection h with h; subst h
    refine ⟨?_, fun y hy => ?_⟩
    · rw [List.map_map]
      rename_i mm
      have : ((·.1) ∘ setRange x.1 mm : Quantity × Range → Quantity) = (·.1) := funext (setRange_fst x.1 mm)
      rw [this]; exact ha.1
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      rw [setRange_fst]; exact ha.2 z hz

theorem mergeRange_some {acc m : List (Quantity × Range)} {x : Quantity × Range} (ha : Merged acc)
    (h : mergeRange acc x = some m) (c : HandClass) (p : Placement) :
    rangedHold m c p = (rangedHold acc c p && x.2.contains (x.1.value c p)) := by
  unfold mergeRange at h
  split at h
  · cases h; simp [rangedHold, List.all_append]
  · rename_i held hl
    cases hmm : Bid.Build.Range.meet held x.2 <;> rw [hmm] at h <;> simp only [Option.map] at h
    · cases h
    injection h with h; subst h
    exact rangedHold_setRange (meet_some hmm) ha.1 (lookup_mem hl)

theorem mergeRange_none {acc : List (Quantity × Range)} {x : Quantity × Range}
    (h : mergeRange acc x = none) (c : HandClass) (p : Placement) :
    (rangedHold acc c p && x.2.contains (x.1.value c p)) = false := by
  unfold mergeRange at h
  split at h
  · cases h
  · rename_i held hl
    cases hmm : Bid.Build.Range.meet held x.2 <;> rw [hmm] at h <;> simp only [Option.map] at h
    rotate_left
    · cases h
    have hn := meet_none hmm (x.1.value c p)
    cases hr : rangedHold acc c p
    · rfl
    · have := List.all_eq_true.mp hr _ (lookup_mem hl)
      simp only at this
      rw [this, Bool.true_and] at hn
      rw [hn]; rfl

theorem foldlM_some (c : HandClass) (p : Placement) :
    ∀ (l acc m : List (Quantity × Range)), Merged acc → (∀ y ∈ l, y.1.isRanged = true) →
      l.foldlM mergeRange acc = some m → Merged m ∧ rangedHold m c p = (rangedHold acc c p && rangedHold l c p)
  | [], acc, m, ha, _, h => by
    simp only [List.foldlM_nil, pure, Option.some.injEq] at h; subst h
    exact ⟨ha, by simp [rangedHold]⟩
  | x :: l, acc, m, ha, hl, h => by
    simp only [List.foldlM_cons, bind, Option.bind] at h
    cases hx : mergeRange acc x with
    | none => rw [hx] at h; cases h
    | some acc' =>
      rw [hx] at h
      have hg := mergeRange_good ha (hl x (List.mem_cons_self ..)) hx
      obtain ⟨g, e⟩ := foldlM_some c p l acc' m hg (fun y hy => hl y (List.mem_cons_of_mem _ hy)) h
      refine ⟨g, ?_⟩
      rw [e, mergeRange_some ha hx]
      simp only [rangedHold, List.all_cons, Bool.and_assoc]

theorem foldlM_none (c : HandClass) (p : Placement) :
    ∀ (l acc : List (Quantity × Range)), Merged acc → (∀ y ∈ l, y.1.isRanged = true) →
      l.foldlM mergeRange acc = none → (rangedHold acc c p && rangedHold l c p) = false
  | [], _, _, _, h => by simp at h
  | x :: l, acc, ha, hl, h => by
    simp only [List.foldlM_cons, bind, Option.bind] at h
    cases hx : mergeRange acc x with
    | none =>
      have := mergeRange_none hx c p
      simp only [rangedHold, List.all_cons] at this ⊢
      revert this
      cases List.all acc _ <;> cases Range.contains _ _ <;> simp
    | some acc' =>
      rw [hx] at h
      have hg := mergeRange_good ha (hl x (List.mem_cons_self ..)) hx
      have e := foldlM_none c p l acc' hg (fun y hy => hl y (List.mem_cons_of_mem _ hy)) h
      rw [mergeRange_some ha hx] at e
      simp only [rangedHold, List.all_cons] at e ⊢
      rw [← e, Bool.and_assoc]

/-- Does a hand of class `c` with its honours at `p` meet atom `a`? A
comparison holds as its suits' lengths do, a note for every hand, and a range
on a quantity as the quantity does. -/
def atomHolds : Atom → HandClass → Placement → Bool
  | (.metric m, r), c, _ => inRange (m.measure c) r
  | (.placed pl, r), _, p => inRange (pl.count p) r
  | (.longer l, _), c, _ => l.holds c
  | (.note _, _), _, _ => true

/-- Do all of `t`'s atoms hold? -/
def allHold (t : List Atom) (c : HandClass) (p : Placement) : Bool := t.all (atomHolds · c p)

theorem mem_foldl_dedupe {α : Type} [BEq α] [LawfulBEq α] (x : α) :
    ∀ (l acc : List α), x ∈ l.foldl (fun acc y => if acc.contains y then acc else acc ++ [y]) acc ↔ x ∈ acc ∨ x ∈ l
  | [], acc => by simp
  | y :: l, acc => by
    rw [List.foldl_cons, mem_foldl_dedupe x l]
    split
    · rename_i h
      have hy : y ∈ acc := List.contains_iff_mem.mp h
      simp only [List.mem_cons]
      constructor
      · rintro (h | h)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | rfl | h)
        · exact .inl h
        · exact .inl hy
        · exact .inr h
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ((h | rfl) | h)
        · exact .inl h
        · exact .inr (.inl rfl)
        · exact .inr (.inr h)
      · rintro (h | rfl | h)
        · exact .inl (.inl h)
        · exact .inl (.inr rfl)
        · exact .inr h

theorem mem_dedupe {α : Type} [BEq α] [LawfulBEq α] {x : α} {l : List α} : x ∈ dedupe l ↔ x ∈ l := by
  unfold dedupe; rw [mem_foldl_dedupe]; simp

theorem all_dedupe {α : Type} [BEq α] [LawfulBEq α] (l : List α) (f : α → Bool) : (dedupe l).all f = l.all f := by
  rw [Bool.eq_iff_iff]; simp only [List.all_eq_true, mem_dedupe]

theorem any_dedupe {α : Type} [BEq α] [LawfulBEq α] (l : List α) (f : α → Bool) : (dedupe l).any f = l.any f := by
  rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, mem_dedupe]

theorem allHold_canon (xs : List Atom) (c : HandClass) (p : Placement) : allHold (canon xs) c p = allHold xs c p := by
  rw [Bool.eq_iff_iff]; simp only [allHold, canon, List.all_eq_true, List.mem_mergeSort]

theorem atomHolds_ranged {q : Quantity} (hq : q.isRanged = true) (r : Range) (c : HandClass) (p : Placement) :
    atomHolds (q, some r) c p = r.contains (q.value c p) := by
  cases q <;> first | rfl | cases hq

theorem ranged_good (t : Term) : ∀ y ∈ ranged t, y.1.isRanged = true := by
  intro y hy
  simp only [ranged, List.mem_append, List.mem_map] at hy
  rcases hy with ⟨b, -, rfl⟩ | ⟨x, -, rfl⟩ <;> rfl

theorem rangedHold_ranged (t : Term) (c : HandClass) (p : Placement) :
    rangedHold (ranged t) c p = (t.bounds.all (·.holds c) && t.placed.all fun (m, r) => r.contains (m.count p)) := by
  simp only [rangedHold, ranged, List.all_append, List.all_map]
  rfl

/-- A term's normal form holds exactly where the term does. -/
theorem normalTerm_some {t : Term} {atoms : List Atom} (h : normalTerm t = some atoms) (c : HandClass)
    (p : Placement) : allHold atoms c p = t.holdsAt c p := by
  unfold normalTerm at h
  cases hf : (ranged t).foldlM mergeRange [] with
  | none => rw [hf] at h; cases h
  | some m =>
    rw [hf] at h
    simp only [bind, Option.bind, pure, Option.some.injEq] at h
    subst h
    obtain ⟨g, e⟩ := foldlM_some c p (ranged t) [] m ⟨List.nodup_nil, by simp⟩ (ranged_good t) hf
    rw [allHold_canon]
    have hm : allHold (m.map fun x => (x.1, some x.2)) c p = rangedHold m c p := by
      simp only [allHold, rangedHold, List.all_map]
      rw [Bool.eq_iff_iff]
      simp only [List.all_eq_true, Function.comp]
      exact ⟨fun h y hy => by rw [← atomHolds_ranged (g.2 y hy)]; exact h y hy,
        fun h y hy => by rw [atomHolds_ranged (g.2 y hy)]; exact h y hy⟩
    have hl : allHold ((dedupe t.longer).map fun l => (.longer l, none)) c p = t.longer.all (·.holds c) := by
      simp only [allHold, List.all_map]; exact all_dedupe _ _
    have hn : allHold ((dedupe t.notes).map fun n => (.note n, none)) c p = true := by
      simp [allHold, atomHolds]
    simp only [allHold, List.all_append] at hm hl hn ⊢
    rw [hm, hl, hn, e, rangedHold_ranged]
    simp only [Term.holdsAt, Term.holds, rangedHold, List.all_nil, Bool.true_and, Bool.and_true]
    cases t.bounds.all (·.holds c) <;> cases t.longer.all (·.holds c) <;> simp

/-- A term dropped for ranges that do not meet holds for no hand. -/
theorem normalTerm_none {t : Term} (h : normalTerm t = none) (c : HandClass) (p : Placement) :
    t.holdsAt c p = false := by
  unfold normalTerm at h
  cases hf : (ranged t).foldlM mergeRange [] with
  | some m => rw [hf] at h; cases h
  | none =>
    have e := foldlM_none c p (ranged t) [] ⟨List.nodup_nil, by simp⟩ (ranged_good t) hf
    rw [rangedHold_ranged] at e
    simp only [rangedHold, List.all_nil, Bool.true_and] at e
    simp only [Term.holdsAt, Term.holds]
    revert e
    cases t.bounds.all (·.holds c) <;> cases t.longer.all (·.holds c) <;> simp

/-- A constraint's terms in normal form admit the hands the constraint does. -/
theorem normalTerms_any (k : Constraint) (c : HandClass) (p : Placement) :
    (normalTerms k).any (allHold · c p) = k.terms.any (·.holdsAt c p) := by
  unfold normalTerms
  rw [any_dedupe]
  induction k.terms with
  | nil => rfl
  | cons t ts ih =>
    rw [List.filterMap_cons, List.any_cons]
    cases hn : normalTerm t with
    | none => simp only [normalTerm_none hn, Bool.false_or]; exact ih
    | some a => rw [List.any_cons, normalTerm_some hn, ih]

theorem tighter_contains {h b : Range} (ht : tighter h b = true) {v : Nat} (hv : h.contains v = true) :
    b.contains v = true := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨b1, b2⟩ := b
  cases h1 <;> cases h2 <;> cases b1 <;> cases b2 <;>
    simp_all [tighter, atLeast, atMost, Bid.Range.contains] <;> omega

theorem tighter_trans {a b c : Range} (h1 : tighter a b = true) (h2 : tighter b c = true) : tighter a c = true := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨c1, c2⟩ := c
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;>
    simp_all [tighter, atLeast, atMost] <;> omega

theorem fits_trans {b h m : Option Range} (h1 : fits b h = true) (h2 : fits h m = true) : fits b m = true := by
  cases b with
  | none => rfl
  | some b =>
    cases h with
    | none => simp [fits] at h1
    | some h =>
      cases m with
      | none => simp [fits] at h2
      | some m => exact tighter_trans h2 h1

theorem atomHolds_fits {q : Quantity} {b h : Option Range} (hf : fits b h = true) {c : HandClass} {p : Placement}
    (hh : atomHolds (q, h) c p = true) : atomHolds (q, b) c p = true := by
  cases q with
  | metric m =>
    cases b with
    | none => rfl
    | some b =>
      cases h with
      | none => simp [fits] at hf
      | some h => exact tighter_contains hf hh
  | placed pl =>
    cases b with
    | none => rfl
    | some b =>
      cases h with
      | none => simp [fits] at hf
      | some h => exact tighter_contains hf hh
  | longer l => exact hh
  | note n => rfl

/-- Every hand `narrow` admits meets `broad` if `narrow` is within it. -/
theorem within_holds {n b : List Atom} (hw : within n b = true) {c : HandClass} {p : Placement}
    (hn : allHold n c p = true) : allHold b c p = true := by
  simp only [allHold, List.all_eq_true] at hn ⊢
  intro x hx
  have := List.all_eq_true.mp hw x hx
  split at this
  · cases this
  · rename_i held hl
    exact atomHolds_fits this (hn _ (lookup_mem hl))

theorem within_trans {m n b : List Atom} (h1 : within m n = true) (h2 : within n b = true) : within m b = true := by
  simp only [within, List.all_eq_true] at h1 h2 ⊢
  intro x hx
  have hb := h2 x hx
  split at hb
  · cases hb
  · rename_i hn hl
    have ha := h1 (x.1, hn) (lookup_mem hl)
    simp only at ha
    split at ha
    · cases ha
    · rename_i hm hl'
      exact fits_trans hb ha

theorem beats_irrefl (x : List Atom × Nat) : beats x x = false := by simp [beats]

theorem eq_of_idx {ts : List (List Atom)} {x y : List Atom × Nat} (hx : x ∈ ts.zipIdx) (hy : y ∈ ts.zipIdx)
    (h : x.2 = y.2) : x = y := by
  rw [List.mem_zipIdx_iff_getElem?] at hx hy
  rw [h, hy] at hx
  exact Prod.ext (Option.some.inj hx).symm h

theorem beats_trans {ts : List (List Atom)} {w z x : List Atom × Nat} (hw : w ∈ ts.zipIdx) (hx : x ∈ ts.zipIdx)
    (h1 : beats w z = true) (h2 : beats z x = true) : beats w x = true := by
  simp only [beats, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h1 h2 ⊢
  obtain ⟨⟨_, wz⟩, o1⟩ := h1
  obtain ⟨⟨_, zx⟩, o2⟩ := h2
  have wx := within_trans zx wz
  refine ⟨⟨fun he => ?_, wx⟩, ?_⟩
  · have := eq_of_idx hw hx he
    subst this
    rcases o1 with o1 | o1
    · rw [zx] at o1; cases o1
    · rcases o2 with o2 | o2
      · rw [wz] at o2; cases o2
      · omega
  · cases hwx : within w.1 x.1
    · exact .inl rfl
    · right
      rcases o1 with o1 | o1
      · rw [within_trans hwx zx] at o1; cases o1
      · rcases o2 with o2 | o2
        · rw [within_trans wz hwx] at o2; cases o2
        · omega

theorem countP_lt {α : Type} {P Q : α → Bool} :
    ∀ {L : List α}, (∀ w ∈ L, P w = true → Q w = true) → ∀ {z : α}, z ∈ L → Q z = true → P z = false →
      L.countP P < L.countP Q
  | [], _, _, hz, _, _ => by cases hz
  | a :: L, hm, z, hz, hq, hp => by
    simp only [List.countP_cons]
    have hm' : ∀ w ∈ L, P w = true → Q w = true := fun w hw => hm w (List.mem_cons_of_mem _ hw)
    have hle : L.countP P ≤ L.countP Q := List.countP_mono_left hm'
    rcases List.mem_cons.mp hz with rfl | hz
    · simp [hq, hp]; omega
    · have := countP_lt hm' hz hq hp
      cases hpa : P a
      · cases Q a <;> simp <;> omega
      · simp [hm a (List.mem_cons_self ..) hpa]; omega

theorem kept_above {ts : List (List Atom)} :
    ∀ (n : Nat) (x : List Atom × Nat), x ∈ ts.zipIdx → ts.zipIdx.countP (beats · x) ≤ n →
      ∃ y ∈ ts.zipIdx, ts.zipIdx.any (beats · y) = false ∧ (y = x ∨ within x.1 y.1 = true) := by
  intro n
  induction n with
  | zero =>
    intro x hx hc
    refine ⟨x, hx, ?_, .inl rfl⟩
    rw [Nat.le_zero, List.countP_eq_zero] at hc
    cases h : ts.zipIdx.any (beats · x)
    · rfl
    · obtain ⟨z, hz, hb⟩ := List.any_eq_true.mp h
      exact absurd hb (by simpa using hc z hz)
  | succ n ih =>
    intro x hx hc
    cases h : ts.zipIdx.any (beats · x)
    · exact ⟨x, hx, h, .inl rfl⟩
    · obtain ⟨z, hz, hb⟩ := List.any_eq_true.mp h
      have hlt : ts.zipIdx.countP (beats · z) < ts.zipIdx.countP (beats · x) :=
        countP_lt (fun w hw hwz => beats_trans hw hx hwz hb) hz hb (beats_irrefl z)
      obtain ⟨y, hy, hk, hyz⟩ := ih z hz (by omega)
      have hxz : within x.1 z.1 = true := by
        simp only [beats, Bool.and_eq_true] at hb; exact hb.1.2
      refine ⟨y, hy, hk, .inr ?_⟩
      rcases hyz with rfl | hyz
      · exact hxz
      · exact within_trans hxz hyz

/-- Leaving out the terms a broader one covers keeps the hands admitted. -/
theorem dropCovered_any (ts : List (List Atom)) (c : HandClass) (p : Placement) :
    (dropCovered ts).any (allHold · c p) = ts.any (allHold · c p) := by
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, dropCovered, List.mem_filterMap]
  constructor
  · rintro ⟨y, ⟨x, hx, hs⟩, hy⟩
    split at hs
    · cases hs
    · cases hs
      rw [List.mem_zipIdx_iff_getElem?] at hx
      exact ⟨x.1, List.mem_of_getElem? hx, hy⟩
  · rintro ⟨t, ht, hh⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ht
    have hx : (t, i) ∈ ts.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hi
    obtain ⟨y, hy, hk, hyx⟩ := kept_above _ (t, i) hx (Nat.le_refl _)
    have hk' : ¬∃ x, x ∈ ts.zipIdx ∧ beats x y = true := by
      intro ⟨z, hz, hb⟩; rw [List.any_eq_false] at hk; exact hk z hz hb
    refine ⟨y.1, ⟨y, hy, by simp only [hk', ↓reduceIte]⟩, ?_⟩
    rcases hyx with rfl | hyx
    · exact hh
    · exact within_holds hyx hh

theorem admits_eq (w : When) (c : HandClass) (p : Placement) : w.admits c p =
    (w.keysHold c p && w.anyOf.all (·.any (·.admits c p)) && w.allOf.all (·.admits c p)) := by
  rw [When.admits]
  split <;> rename_i h <;> simp [h]

theorem admits_empty (c : HandClass) (p : Placement) : ({} : When).admits c p = true := by
  rw [admits_eq]; rfl

theorem inRanges_setSuit {v : Suit → Nat} {rs : Suit → Option Range} {s : Suit} (h : rs s = none) (r : Range) :
    inRanges v (setSuit rs s r) = (inRanges v rs && r.contains (v s)) := by
  cases s <;> simp only [inRanges, setSuit, Suit.all, List.all_cons, List.all_nil] <;>
    simp [h, inRange, Bool.and_comm, Bool.and_left_comm]
theorem put_admits (w : When) (free : When → Bool) (set : When → When) {c : HandClass} {p : Placement} (X : Bool)
    (hset : ∀ v, free v = true → (set v).admits c p = (v.admits c p && X)) (hfree : free {} = true) :
    (w.put free set).admits c p = (w.admits c p && X) := by
  unfold When.put
  split
  · exact hset w (by assumption)
  · rw [admits_eq, admits_eq w]
    simp only [List.all_append, List.all_cons, List.all_nil, hset {} hfree, admits_empty, Bool.true_and,
      Bool.and_true]
    have hk : ({ w with allOf := w.allOf ++ [set {}] } : When).keysHold c p = w.keysHold c p := rfl
    rw [hk]
    simp only [Bool.and_assoc]

theorem add_admits (w : When) (a : Atom) (c : HandClass) (p : Placement) :
    (w.add a).admits c p = (w.admits c p && atomHolds a c p) := by
  obtain ⟨q, r⟩ := a
  cases r with
  | none =>
    cases q with
    | metric m => cases m <;> simp [When.add, atomHolds, inRange]
    | placed pl => cases pl <;> simp [When.add, atomHolds, inRange]
    | longer l =>
      simp only [When.add, atomHolds]
      rw [admits_eq, admits_eq w]
      simp only [When.keysHold, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
      cases l.holds c <;> simp only [Bool.and_true, Bool.and_false, Bool.false_and]
    | note n => simp only [When.add, atomHolds, Bool.and_true]; rw [admits_eq, admits_eq w]; rfl
  | some r =>
    cases q with
    | metric m =>
      simp only [atomHolds, inRange]
      cases hX : r.contains (m.measure c) <;> cases m <;> simp only [When.add] <;>
        refine put_admits _ _ _ _ (fun v hv => ?_) rfl <;>
        simp only [Option.isNone_iff_eq_none] at hv <;> rw [admits_eq, admits_eq v] <;>
        simp only [When.keysHold] <;> (try rw [inRanges_setSuit hv]) <;> simp only [Metric.measure] at hX <;>
        simp only [hv, hX, inRange, inTrumpRange, Bool.and_true, Bool.and_false, Bool.false_and]
    | placed pl =>
      simp only [atomHolds, inRange]
      cases hX : r.contains (pl.count p) <;> cases pl <;> simp only [When.add] <;>
        refine put_admits _ _ _ _ (fun v hv => ?_) rfl <;>
        simp only [Option.isNone_iff_eq_none] at hv <;> rw [admits_eq, admits_eq v] <;>
        simp only [When.keysHold] <;> (try rw [inRanges_setSuit hv]) <;>
        simp only [hv, hX, inRange, inTrumpRange, Bool.and_true, Bool.and_false, Bool.false_and]
    | longer l =>
      simp only [When.add, atomHolds]
      rw [admits_eq, admits_eq w]
      simp only [When.keysHold, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
      cases l.holds c <;> simp only [Bool.and_true, Bool.and_false, Bool.false_and]
    | note n => simp only [When.add, atomHolds, Bool.and_true]; rw [admits_eq, admits_eq w]; rfl

theorem foldl_add_admits (c : HandClass) (p : Placement) :
    ∀ (atoms : List Atom) (w : When), (atoms.foldl When.add w).admits c p = (w.admits c p && allHold atoms c p)
  | [], w => by simp [allHold]
  | a :: atoms, w => by
    rw [List.foldl_cons, foldl_add_admits c p atoms, add_admits]
    simp only [allHold, List.all_cons, Bool.and_assoc]

theorem add_anyOf (w : When) (a : Atom) : (w.add a).anyOf = w.anyOf := by
  obtain ⟨q, r⟩ := a
  cases r with
  | none => cases q with
    | metric m => cases m <;> rfl
    | placed pl => cases pl <;> rfl
    | longer => rfl
    | note => rfl
  | some r => cases q with
    | metric m => cases m <;> simp only [When.add, When.put] <;> split <;> rfl
    | placed pl => cases pl <;> simp only [When.add, When.put] <;> split <;> rfl
    | longer => rfl
    | note => rfl

theorem foldl_add_anyOf : ∀ (atoms : List Atom) (w : When), (atoms.foldl When.add w).anyOf = w.anyOf
  | [], _ => rfl
  | a :: atoms, w => by rw [List.foldl_cons, foldl_add_anyOf atoms, add_anyOf]

theorem termWhen_anyOf (atoms : List Atom) : (termWhen atoms).anyOf = none := foldl_add_anyOf atoms {}

/-- A term's `when` admits the hands that meet all its atoms. -/
theorem termWhen_admits (atoms : List Atom) (c : HandClass) (p : Placement) :
    (termWhen atoms).admits c p = allHold atoms c p := by
  have h := foldl_add_admits c p atoms {}
  rw [admits_empty, Bool.true_and] at h
  rw [← h]
  unfold termWhen
  generalize atoms.foldl When.add {} = w
  have hl : (w.longer.mergeSort fun a b => decide (longerText a ≤ longerText b)).all (·.holds c) =
      w.longer.all (·.holds c) := by
    rw [Bool.eq_iff_iff]; simp only [List.all_eq_true, List.mem_mergeSort]
  rw [admits_eq, admits_eq w]
  simp only [When.keysHold, hl]

theorem admits_withAnyOf {w : When} (hw : w.anyOf = none) (vs : List When) (c : HandClass) (p : Placement) :
    ({ w with anyOf := some vs } : When).admits c p = (w.admits c p && vs.any (·.admits c p)) := by
  rw [admits_eq, admits_eq w, hw]
  have hk : ({ w with anyOf := some vs } : When).keysHold c p = w.keysHold c p := rfl
  simp only [hk, Option.all_some, Option.all_none, Bool.and_true]
  cases w.keysHold c p <;> cases vs.any (·.admits c p) <;> simp

theorem admits_withAllOf (w : When) (l : List When) (c : HandClass) (p : Placement) :
    ({ w with allOf := w.allOf ++ l } : When).admits c p = (w.admits c p && l.all (·.admits c p)) := by
  rw [admits_eq, admits_eq w]
  have hk : ({ w with allOf := w.allOf ++ l } : When).keysHold c p = w.keysHold c p := rfl
  simp only [hk, List.all_append, Bool.and_assoc]

theorem admits_anyOnly (vs : List When) (c : HandClass) (p : Placement) :
    ({ anyOf := some vs } : When).admits c p = vs.any (·.admits c p) := by
  have h := admits_withAnyOf (w := {}) rfl vs c p
  rw [admits_empty, Bool.true_and] at h
  exact h

theorem any_termWhen (l : List (List Atom)) (c : HandClass) (p : Placement) :
    (l.map termWhen).any (·.admits c p) = l.any (allHold · c p) := by
  simp only [List.any_map, Function.comp_def, termWhen_admits]

theorem allHold_sub {t u : List Atom} (h : ∀ a ∈ u, a ∈ t) {c : HandClass} {p : Placement}
    (ht : allHold t c p = true) : allHold u c p = true := by
  simp only [allHold, List.all_eq_true] at ht ⊢
  exact fun a ha => ht a (h a ha)

theorem allHold_split {t shared : List Atom} (hs : ∀ a ∈ shared, a ∈ t) (c : HandClass) (p : Placement) :
    allHold t c p = (allHold shared c p && allHold (t.filter fun a => !shared.contains a) c p) := by
  rw [Bool.eq_iff_iff]
  simp only [allHold, Bool.and_eq_true, List.all_eq_true]
  constructor
  · intro h; exact ⟨fun a ha => h a (hs a ha), fun a ha => h a (List.mem_filter.mp ha).1⟩
  · rintro ⟨h1, h2⟩ a ha
    by_cases hm : shared.contains a = true
    · exact h1 a (List.contains_iff_mem.mp hm)
    · exact h2 a (List.mem_filter.mpr ⟨ha, by simp only [Bool.not_eq_true] at hm; rw [hm]; rfl⟩)

theorem eq_of_length_le_one {α : Type} {l : List α} (h : l.length ≤ 1) {x y : α} (hx : x ∈ l) (hy : y ∈ l) :
    x = y := by
  match l, h with
  | [a], _ => simp at hx hy; rw [hx, hy]

/-- Every way to take one of each list. -/
theorem mem_combos {α : Type} (P : α → Prop) :
    ∀ (ls : List (List α)), (∀ l ∈ ls, ∃ x ∈ l, P x) → ∃ cs ∈ combos ls, ∀ x ∈ cs, P x
  | [], _ => ⟨[], by simp [combos], by simp⟩
  | l :: ls, h => by
    obtain ⟨x, hx, px⟩ := h l (List.mem_cons_self ..)
    obtain ⟨cs, hcs, pcs⟩ := mem_combos P ls (fun l' hl' => h l' (List.mem_cons_of_mem _ hl'))
    refine ⟨x :: cs, ?_, ?_⟩
    · simp only [combos, List.mem_flatMap, List.mem_map]
      exact ⟨x, hx, cs, hcs, rfl⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact px
      · exact pcs y hy

/-- Where every way to take one case of each choice covers a term, the hands
meeting a case of every choice are those meeting a term. -/
theorem factors_any {rest : List (List Atom)} {gs : List (List Quantity)} (c : HandClass) (p : Placement)
    (hf : factors rest (gs.map fun g => dedupe (rest.map (project · g))) = true) :
    (gs.map fun g => dedupe (rest.map (project · g))).all (·.any (allHold · c p)) = rest.any (allHold · c p) := by
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, List.any_eq_true]
  constructor
  · intro h
    obtain ⟨cs, hcs, pcs⟩ := mem_combos (fun u => allHold u c p = true) _ h
    have := List.all_eq_true.mp hf cs hcs
    obtain ⟨r, hr, hcov⟩ := List.any_eq_true.mp this
    refine ⟨r, hr, ?_⟩
    simp only [allHold, List.all_eq_true] at hcov ⊢
    intro a ha
    obtain ⟨u, hu, hau⟩ := List.any_eq_true.mp (hcov a ha)
    have := pcs u hu
    simp only [allHold, List.all_eq_true] at this
    exact this a (List.contains_iff_mem.mp hau)
  · rintro ⟨r, hr, hh⟩ cs hcs
    obtain ⟨g, -, rfl⟩ := List.mem_map.mp hcs
    refine ⟨project r g, mem_dedupe.mpr (List.mem_map_of_mem hr), ?_⟩
    exact allHold_sub (fun a ha => (List.mem_filter.mp ha).1) hh

theorem unsatisfiable_admits (c : HandClass) (p : Placement) (hc : (c.hcp : Int) < unsatisfiableHcp) :
    ({ hcp := some { min := some unsatisfiableHcp }, notes := ["unsatisfiable"] } : When).admits c p = false := by
  rw [admits_eq]
  have : inRange c.hcp (some { min := some unsatisfiableHcp }) = false := by
    simp only [inRange, Bid.Range.contains, Option.all_some, Option.all_none, Bool.and_true, decide_eq_false_iff_not]
    omega
  simp only [When.keysHold, this, Bool.false_and]

/-- The `when` of a constraint admits exactly the hands the constraint does,
each with fewer HCP than an unsatisfiable `when` asks for. -/
theorem admits_whenOf (k : Constraint) (c : HandClass) (p : Placement) (hc : (c.hcp : Int) < unsatisfiableHcp) :
    (whenOf k).admits c p = k.terms.any (·.holdsAt c p) := by
  rw [← normalTerms_any, ← dropCovered_any]
  unfold whenOf
  generalize dropCovered (normalTerms k) = T
  cases T with
  | nil => exact unsatisfiable_admits c p hc
  | cons first more =>
    dsimp only
    generalize hs : first.filter (fun a => (first :: more).all (·.contains a)) = shared
    have hsub : ∀ t ∈ first :: more, ∀ a ∈ shared, a ∈ t := by
      intro t ht a ha
      rw [← hs] at ha
      exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.mem_filter.mp ha).2 t ht)
    generalize hr : dedupe ((first :: more).map fun t => t.filter fun a => !shared.contains a) = rest
    have hT : (first :: more).any (allHold · c p) = (allHold shared c p && rest.any (allHold · c p)) := by
      rw [← hr, any_dedupe, List.any_map]
      rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true, Function.comp_def, Bool.and_eq_true]
      constructor
      · rintro ⟨t, ht, hh⟩
        rw [allHold_split (hsub t ht)] at hh
        simp only [Bool.and_eq_true] at hh
        exact ⟨hh.1, t, ht, hh.2⟩
      · rintro ⟨h1, t, ht, h2⟩
        exact ⟨t, ht, by rw [allHold_split (hsub t ht), h1, h2]; rfl⟩
    rw [hT]
    have hw := termWhen_admits shared c p
    have hna := termWhen_anyOf shared
    split
    · split
      · rename_i hf
        split
        · rename_i one hone
          rw [admits_withAnyOf hna, hw, any_termWhen]
          have := factors_any c p hf
          rw [hone] at this
          simp only [List.all_cons, List.all_nil, Bool.and_true] at this
          rw [this]
        · rw [admits_withAllOf, hw, List.all_map]
          have hc1 : ∀ cs : List (List Atom), ({ anyOf := some (cs.map termWhen) } : When).admits c p =
              cs.any (allHold · c p) := fun cs => by rw [admits_anyOnly, any_termWhen]
          simp only [Function.comp_def, hc1]
          rw [factors_any c p hf]
      · rw [admits_withAnyOf hna, hw, any_termWhen]
    · rename_i hlen
      rw [hw]
      have hr1 : rest.length ≤ 1 := by omega
      have hfirst : (first.filter fun a => !shared.contains a) ∈ rest := by
        rw [← hr]; exact mem_dedupe.mpr (List.mem_map_of_mem (List.mem_cons_self ..))
      have hnil : (first.filter fun a => !shared.contains a) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro a ha
        have hall : ∀ t ∈ first :: more, a ∈ t := by
          intro t ht
          have ht' : (t.filter fun a => !shared.contains a) ∈ rest := by
            rw [← hr]; exact mem_dedupe.mpr (List.mem_map_of_mem ht)
          have := eq_of_length_le_one hr1 ht' hfirst
          rw [← this] at ha
          exact (List.mem_filter.mp ha).1
        have hsa : a ∈ shared := by
          rw [← hs]
          exact List.mem_filter.mpr ⟨hall first (List.mem_cons_self ..),
            List.all_eq_true.mpr fun t ht => List.contains_iff_mem.mpr (hall t ht)⟩
        have := (List.mem_filter.mp ha).2
        simp only [Bool.not_eq_true'] at this
        rw [List.contains_iff_mem.mpr hsa] at this
        cases this
      have : rest.any (allHold · c p) = true :=
        List.any_eq_true.mpr ⟨_, hfirst, by rw [hnil]; rfl⟩
      rw [this, Bool.and_true]

theorem hcp_le_cards : ∀ (l : List Card), (l.map (·.rank.hcp)).sum ≤ 4 * l.length
  | [] => by simp
  | x :: l => by
    have := hcp_le_cards l
    have hx : x.rank.hcp ≤ 4 := by cases x.rank <;> decide
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- A hand has fewer HCP than an unsatisfiable `when` asks for. -/
theorem hand_hcp_lt (h : Hand) : (h.toClass.hcp : Int) < unsatisfiableHcp := by
  have := hcp_le_cards h.cards
  have hs := h.size
  simp only [Hand.toClass, Hand.hcp, unsatisfiableHcp, handSize] at this hs ⊢
  omega

/-- For a hand, with its honours at any placement, the `when` of a constraint
holds exactly when the constraint does. -/
theorem admits_whenOf_hand (k : Constraint) (h : Hand) (p : Placement) :
    (whenOf k).admits h.toClass p = k.terms.any (·.holdsAt h.toClass p) :=
  admits_whenOf k h.toClass p (hand_hcp_lt h)

end Bid.Build
