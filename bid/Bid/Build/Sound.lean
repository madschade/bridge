import Bid.Build.Check

/-!
# The checks proved

In: `check`'s definitions. Out: theorems that its checks at a position report
exactly what they say.

- `cover` (`coverGap_ne_zero`): some hands have no call at a position exactly
  when it has no bare `else` and some hand the deck allows, of the first
  situation's domain, at some placement of its honours, takes no offer
  (`System.pick` gives none).

`placements_nonempty`, that every class has a placement, is checked with
`native_decide`, which trusts Lean's compiled code.
-/

namespace Bid.Build

theorem Hands.beq_mk (w s w' s' : Nat) : (Hands.mk w s == Hands.mk w' s') = (w == w' && s == s') := rfl

theorem Hands.bne_zero (a : Hands) : (a != 0) = true ↔ a.whole ≠ 0 ∨ a.split ≠ 0 := by
  cases a with
  | mk w s =>
    show (!(Hands.mk w s == Hands.mk 0 0)) = true ↔ _
    rw [Hands.beq_mk]
    simp only [Bool.not_and, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]

theorem testBit_without (a b i : Nat) : (without a b).testBit i = (a.testBit i && !b.testBit i) := by
  rw [without, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl

theorem foldl_or_whole (l : List Hands) (acc : Hands) :
    (l.foldl (· ||| ·) acc).whole = l.foldl (fun a h => a ||| h.whole) acc.whole := by
  induction l generalizing acc with
  | nil => rfl
  | cons h t ih => rw [List.foldl_cons, List.foldl_cons, ih]; rfl

theorem foldl_or_split (l : List Hands) (acc : Hands) :
    (l.foldl (· ||| ·) acc).split = l.foldl (fun a h => a ||| h.split) acc.split := by
  induction l generalizing acc with
  | nil => rfl
  | cons h t ih => rw [List.foldl_cons, List.foldl_cons, ih]; rfl

theorem testBit_foldl_or_map {α : Type} (l : List α) (f : α → Nat) (acc i : Nat) :
    (l.foldl (fun a x => a ||| f x) acc).testBit i = (acc.testBit i || l.any fun x => (f x).testBit i) := by
  induction l generalizing acc with
  | nil => simp
  | cons x t ih => rw [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

theorem testBit_fastMask_some (k : Constraint) {i : Nat} {c : HandClass} (hc : HandClass.all[i]? = some c) :
    k.fastMask.testBit i = k.holds c := by
  rw [Constraint.fastMask_eq, Constraint.testBit_mask, hc]; rfl

theorem testBit_fastMask_none (k : Constraint) {i : Nat} (hc : HandClass.all[i]? = none) :
    k.fastMask.testBit i = false := by
  rw [Constraint.fastMask_eq, Constraint.testBit_mask, hc]; rfl

theorem gapOf_catchAll {o : Offers} (h : o.catchAll.isSome = true) (r : Hands) (ms : List Hands) :
    gapOf o r ms = 0 := by
  simp [gapOf, h]

theorem foldl_or_zero_split (l : List Nat) :
    (l.foldl (fun a (_ : Nat) => a ||| 0) 0) = 0 := by
  induction l with
  | nil => rfl
  | cons x t ih => simpa using ih

/-- Where no offer asks where honours are: some hand has no call, exactly when
there is no bare `else` and some class the deck allows, within the domain,
meets no offer's needs. -/
theorem coverGap_plain (d : Nat) (o : Offers) (hr : o.refined = false) :
    (coverGap d o != 0) = true ↔ o.catchAll = none ∧ ∃ i c, HandClass.all[i]? = some c ∧ d.testBit i = true ∧
      o.domain.holds c = true ∧ ∀ x ∈ o.offers, x.needs.holdsAt c default = false := by
  have plain : ∀ x ∈ o.offers, x.needs.hasPlaced = false := fun x hx => by
    simpa using List.any_eq_false.mp hr x hx
  cases hca : o.catchAll with
  | some x =>
    rw [coverGap, gapOf_catchAll (by simp [hca])]
    simp only [reduceCtorEq, false_and, iff_false]
    decide
  | none =>
    simp only [true_and]
    have hu : universeOf d o = {} := by simp [universeOf, hr]
    rw [Hands.bne_zero]
    unfold coverGap gapOf reachableOf masksOf
    rw [hu]
    simp only [hca, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Hands.without, Universe.lift,
      Universe.mask]
    rw [foldl_or_whole, foldl_or_split]
    simp only [List.foldl_map]
    have hs : ∀ (l : List Offer), l.foldl (fun a (_ : Offer) => a ||| 0) (0 : Hands).split = 0 := by
      intro l
      induction l with
      | nil => rfl
      | cons x t ih => simpa using ih
    rw [hs]
    simp only [show without 0 0 = 0 from rfl, ne_eq, not_true_eq_false, or_false,
      show (0 : Hands).whole = 0 from rfl]
    rw [← ne_eq, ne_zero_iff_testBit]
    constructor
    · rintro ⟨i, hi⟩
      rw [testBit_without, testBit_foldl_or_map, Nat.testBit_and] at hi
      cases hc : HandClass.all[i]? with
      | none => simp [testBit_fastMask_none _ hc] at hi
      | some c =>
        simp only [testBit_fastMask_some _ hc, Bool.and_eq_true, Bool.not_eq_true',
          Bool.or_eq_false_iff, List.any_eq_false] at hi
        obtain ⟨⟨hd, hdom⟩, -, hx⟩ := hi
        refine ⟨i, c, hc, hd, hdom, fun x hxm => ?_⟩
        rw [Constraint.holdsAt_of_hasPlaced (plain x hxm)]
        simpa using hx x hxm
    · rintro ⟨i, c, hc, hd, hdom, hx⟩
      refine ⟨i, ?_⟩
      rw [testBit_without, testBit_foldl_or_map, Nat.testBit_and, testBit_fastMask_some _ hc, hd, hdom]
      simp only [Bool.and_self, Bool.true_and, Bool.not_eq_true', Bool.or_eq_false_iff, Nat.zero_testBit,
        true_and, List.any_eq_false]
      intro x hxm
      rw [testBit_fastMask_some _ hc, ← Constraint.holdsAt_of_hasPlaced (plain x hxm) c default]
      simp [hx x hxm]

/-- The split hands of `u`, in order: each split class with each of its
placements. -/
def Universe.pairs (u : Universe) : List (Nat × Placement) :=
  u.split.toList.flatMap fun (i, ps) => ps.toList.map (i, ·)

theorem foldl_append_blocks (l : List (Nat × Array Placement)) (f : Nat → Placement → Bool) (acc : Array Bool) :
    l.foldl (fun acc (ip : Nat × Array Placement) => acc ++ (ip.2.toList.map (f ip.1)).toArray) acc =
      acc ++ ((l.flatMap fun (i, ps) => ps.toList.map (i, ·)).map fun ip => f ip.1 ip.2).toArray := by
  induction l generalizing acc with
  | nil => simp
  | cons x t ih =>
    rw [List.foldl_cons, ih]
    rw [← Array.toList_inj]
    simp [List.map_map, Function.comp_def]

theorem replicate_eq_map (ps : Array Placement) (b : Bool) :
    Array.replicate ps.size b = (ps.toList.map fun _ => b).toArray := by
  rw [← Array.toList_inj]
  simp [List.map_const']

theorem foldl_push_eq (ps : Array Placement) (g : Placement → Bool) (acc : Array Bool) :
    ps.foldl (fun acc p => acc.push (g p)) acc = acc ++ (ps.toList.map g).toArray := by
  rw [← Array.foldl_toList]
  induction ps.toList generalizing acc with
  | nil => simp
  | cons x t ih =>
    rw [List.foldl_cons, ih]
    rw [← Array.toList_inj]
    simp

theorem lift_split (u : Universe) (h m : Nat) (hu : u.holdable = some h) :
    (u.lift m).split =
      Mask.ofArray ((u.pairs.map fun ip => (Mask.toBits m HandClass.all.size).getD ip.1 false).toArray) := by
  unfold Universe.lift
  rw [hu]
  simp only
  congr 1
  rw [← Array.foldl_toList]
  have := foldl_append_blocks u.split.toList (fun i _ => (Mask.toBits m HandClass.all.size).getD i false)
    (Array.mkEmpty u.splitSize)
  simp only [← replicate_eq_map] at this
  rw [this, Universe.pairs]
  rw [← Array.toList_inj]
  simp

theorem foldl_congr_mem {α β : Type} (l : List α) (f g : β → α → β) (acc : β)
    (h : ∀ b, ∀ x ∈ l, f b x = g b x) : l.foldl f acc = l.foldl g acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons x t ih =>
    rw [List.foldl_cons, List.foldl_cons, h acc x (by simp)]
    exact ih _ fun b y hy => h b y (by simp [hy])

theorem getD_toBits_fastMask (t : Term) {i : Nat} {c : HandClass} (hc : HandClass.all[i]? = some c) :
    (Mask.toBits t.fastMask HandClass.all.size).getD i false = t.holds c := by
  have hi : i < HandClass.all.size := (Array.getElem?_eq_some_iff.mp hc).1
  rw [Mask.getD_toBits, Term.testBit_fastMask, hc, decide_eq_true hi]
  rfl

theorem filter_bits_eq (l : List Term) (f : Term → Array Bool) (g : Term → List (Placed × Range))
    (q : Term → Bool) (i : Nat) (h : ∀ t ∈ l, (f t).getD i false = q t) :
    (l.map fun t => (f t, g t)).filter (fun (bits, _) => bits.getD i false) = (l.filter q).map fun t => (f t, g t) := by
  induction l with
  | nil => rfl
  | cons t ts ih =>
    rw [List.map_cons, List.filter_cons, List.filter_cons, ih (fun x hx => h x (by simp [hx]))]
    have ht : (f t).getD i false = q t := h t (by simp)
    show (if (f t).getD i false = true then _ else _) = _
    rw [ht]
    split <;> rfl

/-- One split class's block of `Universe.mask`: the constraint at each of its
placements. -/
theorem mask_block (k : Constraint) {i : Nat} {c : HandClass} (hc : HandClass.all[i]? = some c)
    (ps : Array Placement) (acc : Array Bool) :
    (let held := (k.terms.map fun t => (Mask.toBits t.fastMask HandClass.all.size, t.placed)).filter
        fun (bits, _) => bits.getD i false
     if held.isEmpty then acc ++ Array.replicate ps.size false
     else if held.any (·.2.isEmpty) then acc ++ Array.replicate ps.size true
     else ps.foldl (init := acc) fun acc p =>
       acc.push (held.any fun (_, placed) => placed.all fun (m, r) => r.contains (m.count p))) =
      acc ++ (ps.toList.map (k.holdsAt c ·)).toArray := by
  have hheld := filter_bits_eq k.terms (fun t => Mask.toBits t.fastMask HandClass.all.size) (·.placed)
    (·.holds c) i (fun t _ => getD_toBits_fastMask t hc)
  simp only
  rw [hheld]
  split
  · rename_i he
    rw [replicate_eq_map]
    congr 3
    funext p
    simp only [List.isEmpty_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff] at he
    symm
    unfold Constraint.holdsAt
    rw [List.any_eq_false]
    intro t ht
    simp [Term.holdsAt, he t ht]
  · split
    · rename_i _ ha
      rw [replicate_eq_map]
      congr 3
      funext p
      simp only [List.any_map, List.any_filter, List.any_eq_true, Function.comp_def, Bool.and_eq_true] at ha
      obtain ⟨t, ht, hh, hp⟩ := ha
      symm
      unfold Constraint.holdsAt
      rw [List.any_eq_true]
      refine ⟨t, ht, ?_⟩
      simp only [List.isEmpty_iff] at hp
      simp [Term.holdsAt, hh, hp]
    · rw [foldl_push_eq]
      congr 3
      funext p
      unfold Constraint.holdsAt
      simp only [List.any_map, Function.comp_def, List.any_filter, Term.holdsAt]

theorem getElem?_eq_some_getElem! {α : Type} [Inhabited α] (a : Array α) {i : Nat} (h : i < a.size) :
    a[i]? = some a[i]! := by
  simp [h]

theorem mask_split (u : Universe) (k : Constraint) (h : Nat) (hu : u.holdable = some h)
    (hs : ∀ ip ∈ u.split.toList, ip.1 < HandClass.all.size) :
    (u.mask k).split = Mask.ofArray ((u.pairs.map fun ip => k.holdsAt HandClass.all[ip.1]! ip.2).toArray) := by
  unfold Universe.mask
  rw [hu]
  simp only
  congr 1
  rw [← Array.foldl_toList]
  rw [foldl_congr_mem _ _ (fun acc (ip : Nat × Array Placement) =>
      acc ++ (ip.2.toList.map (k.holdsAt HandClass.all[ip.1]! ·)).toArray)]
  · rw [foldl_append_blocks u.split.toList (fun i p => k.holdsAt HandClass.all[i]! p), Universe.pairs]
    rw [← Array.toList_inj]
    simp
  · intro acc ip hip
    have hc := getElem?_eq_some_getElem! HandClass.all (hs ip hip)
    exact mask_block k hc ip.2 acc

theorem refined_holdable (d : Nat) (o : Offers) : (Universe.refined d o).holdable = some d := rfl

theorem mem_membersFast {m len i : Nat} : i ∈ (Mask.membersFast m len).toList ↔ i < len ∧ m.testBit i = true := by
  rw [← Mask.members_eq_membersFast]
  simp [Mask.members]

theorem refined_split_lt (d : Nat) (o : Offers) :
    ∀ ip ∈ (Universe.refined d o).split.toList, ip.1 < HandClass.all.size := by
  intro ip hip
  simp only [Universe.refined, Array.toList_map, List.mem_map] at hip
  obtain ⟨i, hi, rfl⟩ := hip
  exact (mem_membersFast.mp hi).1

theorem mem_refined_pairs (d : Nat) (o : Offers) (i : Nat) (p : Placement) :
    (i, p) ∈ (Universe.refined d o).pairs ↔
      (i < HandClass.all.size ∧ (Universe.refined d o).splitMask.testBit i = true) ∧
        p ∈ placements HandClass.all[i]! := by
  simp only [Universe.pairs, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨j, ps⟩, hj, q, hq, rfl, rfl⟩
    simp only [Universe.refined, Array.toList_map, List.mem_map, Prod.mk.injEq] at hj
    obtain ⟨k, hk, rfl, rfl⟩ := hj
    exact ⟨mem_membersFast.mp hk, by simpa using hq⟩
  · rintro ⟨hm, hp⟩
    refine ⟨(i, (placements HandClass.all[i]!).toArray), ?_, p, by simpa using hp, rfl, rfl⟩
    simp only [Universe.refined, Array.toList_map, List.mem_map]
    exact ⟨i, mem_membersFast.mpr hm, rfl⟩

theorem testBit_ofArray_map {α : Type} (l : List α) (g : α → Bool) (n : Nat) :
    (Mask.ofArray (l.map g).toArray).testBit n = (l[n]?.map g).getD false := by
  rw [Mask.testBit_ofArray]
  by_cases h : n < l.length
  · simp [h, Array.getD_eq_getD_getElem?]
  · simp [h, Array.getD_eq_getD_getElem?]

theorem testBit_asked_terms (ts : List Term) (m i : Nat) :
    (ts.foldl (fun m t => if t.placed.isEmpty then m else m ||| t.fastMask) m).testBit i =
      (m.testBit i || ts.any fun t => !t.placed.isEmpty && t.fastMask.testBit i) := by
  induction ts generalizing m with
  | nil => simp
  | cons t ts ih =>
    rw [List.foldl_cons, ih, List.any_cons]
    split <;> rename_i he <;> simp [he, Nat.testBit_or, Bool.or_assoc]

theorem testBit_asked (xs : List Offer) (m i : Nat) :
    (xs.foldl (fun m x => x.needs.terms.foldl (fun m t => if t.placed.isEmpty then m else m ||| t.fastMask) m) m).testBit i =
      (m.testBit i || xs.any fun x => x.needs.terms.any fun t => !t.placed.isEmpty && t.fastMask.testBit i) := by
  induction xs generalizing m with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih, testBit_asked_terms, List.any_cons, Bool.or_assoc]

/-- A class no term that bounds where honours are admits: a constraint holds
alike at its every placement. -/
theorem holdsAt_of_unasked (k : Constraint) {i : Nat} {c : HandClass} (hc : HandClass.all[i]? = some c)
    (h : (k.terms.any fun t => !t.placed.isEmpty && t.fastMask.testBit i) = false) (p : Placement) :
    k.holdsAt c p = k.holds c := by
  obtain ⟨ts⟩ := k
  unfold Constraint.holdsAt Constraint.holds
  simp only at h ⊢
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.any_cons, Bool.or_eq_false_iff] at h
    rw [List.any_cons, List.any_cons, ih h.2]
    congr 1
    cases hp : t.placed.isEmpty
    · have hf : t.fastMask.testBit i = false := by simpa [hp] using h.1
      have hh : t.holds c = false := by
        rw [Term.testBit_fastMask, hc] at hf; exact hf
      simp [Term.holdsAt, hh]
    · exact Term.holdsAt_of_placed_nil (List.isEmpty_iff.mp hp) c p

theorem testBit_refined_splitMask (d : Nat) (o : Offers) (i : Nat) :
    (Universe.refined d o).splitMask.testBit i =
      ((o.offers.any fun x => x.needs.terms.any fun t => !t.placed.isEmpty && t.fastMask.testBit i) && d.testBit i) := by
  show (_ &&& d).testBit i = _
  rw [Nat.testBit_and, testBit_asked]
  simp

theorem unasked_of_splitMask {d : Nat} {o : Offers} {i : Nat} (hsm : (Universe.refined d o).splitMask.testBit i = false)
    (hd : d.testBit i = true) :
    ∀ x ∈ o.offers, (x.needs.terms.any fun t => !t.placed.isEmpty && t.fastMask.testBit i) = false := by
  rw [testBit_refined_splitMask, hd, Bool.and_true, List.any_eq_false] at hsm
  intro x hx
  simpa using hsm x hx

/-- Every class has a placement: checked by running the compiled code over
the universe (`native_decide`), like `HandClass.all_size`. -/
theorem placements_nonempty : HandClass.all.all (fun c => !(placements c).isEmpty) = true := by native_decide

theorem exists_placement {i : Nat} {c : HandClass} (hc : HandClass.all[i]? = some c) :
    ∃ p, p ∈ placements c := by
  have hi : i < HandClass.all.size := (Array.getElem?_eq_some_iff.mp hc).1
  have he := (Array.all_eq_true.mp placements_nonempty) i hi
  rw [(Array.getElem?_eq_some_iff.mp hc).2] at he
  cases hp : placements c with
  | nil => simp [hp] at he
  | cons q _ => exact ⟨q, by simp⟩

theorem getElem!_of_some {i : Nat} {c : HandClass} (hc : HandClass.all[i]? = some c) : HandClass.all[i]! = c := by
  have hi : i < HandClass.all.size := (Array.getElem?_eq_some_iff.mp hc).1
  have := getElem?_eq_some_getElem! HandClass.all hi
  rw [hc] at this
  exact (Option.some_inj.mp this).symm

theorem exists_of_getElem? {α β : Type} {P : List α} {f : α → Bool} {g : β → α → Bool} (xs : List β)
    (h : ∃ n : Nat, ((P[n]?.map f).getD false && !xs.any fun x => (P[n]?.map (g x)).getD false) = true) :
    ∃ a ∈ P, f a = true ∧ ∀ x ∈ xs, g x a = false := by
  obtain ⟨n, hn⟩ := h
  cases hp : P[n]? with
  | none => simp [hp] at hn
  | some a =>
    simp only [hp, Option.map_some, Option.getD_some, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
      Bool.not_eq_true] at hn
    exact ⟨a, List.mem_of_getElem? hp, hn.1, hn.2⟩

theorem split_hand (d : Nat) (o : Offers) {i : Nat} {p : Placement} (hm : (i, p) ∈ (Universe.refined d o).pairs)
    (hR : (Mask.toBits (d &&& o.domain.fastMask) HandClass.all.size).getD i false = true)
    (hx : ∀ x ∈ o.offers, x.needs.holdsAt HandClass.all[i]! p = false) :
    ∃ i c p, HandClass.all[i]? = some c ∧ p ∈ placements c ∧ d.testBit i = true ∧ o.domain.holds c = true ∧
      ∀ x ∈ o.offers, x.needs.holdsAt c p = false := by
  have hmem := (mem_refined_pairs d o i p).mp hm
  have hi : i < HandClass.all.size := hmem.1.1
  have hc := getElem?_eq_some_getElem! HandClass.all hi
  rw [Mask.getD_toBits, decide_eq_true hi, Bool.true_and, Nat.testBit_and, Bool.and_eq_true] at hR
  exact ⟨i, _, p, hc, hmem.2, hR.1, by rw [← testBit_fastMask_some _ hc]; exact hR.2, hx⟩

/-- Where an offer asks where honours are: some hand has no call, exactly when
there is no bare `else` and some hand of a class the deck allows, within the
domain, at one of its placements, meets no offer's needs. -/
theorem coverGap_refined (d : Nat) (o : Offers) (hr : o.refined = true) :
    (coverGap d o != 0) = true ↔ o.catchAll = none ∧ ∃ i c p, HandClass.all[i]? = some c ∧ p ∈ placements c ∧
      d.testBit i = true ∧ o.domain.holds c = true ∧ ∀ x ∈ o.offers, x.needs.holdsAt c p = false := by
  cases hca : o.catchAll with
  | some x =>
    rw [coverGap, gapOf_catchAll (by simp [hca])]
    simp only [reduceCtorEq, false_and, iff_false]
    decide
  | none =>
    simp only [true_and]
    have hu : universeOf d o = Universe.refined d o := by simp [universeOf, hr]
    let u := Universe.refined d o
    have hs := refined_split_lt d o
    rw [Hands.bne_zero]
    unfold coverGap gapOf reachableOf masksOf
    rw [hu]
    simp only [hca, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Hands.without]
    rw [foldl_or_whole, foldl_or_split, lift_split _ d _ (refined_holdable d o)]
    simp only [List.foldl_map]
    have hlw : ((Universe.refined d o).lift (d &&& o.domain.fastMask)).whole =
        without ((d &&& o.domain.fastMask) &&& d) (Universe.refined d o).splitMask := rfl
    have hmw : ∀ y : Offer, ((Universe.refined d o).mask y.needs).whole =
        without (y.needs.fastMask &&& d) (Universe.refined d o).splitMask := fun _ => rfl
    have hms := fun (y : Offer) => mask_split (Universe.refined d o) y.needs d rfl hs
    rw [hlw]
    simp only [hmw, hms, show (0 : Hands).whole = 0 from rfl, show (0 : Hands).split = 0 from rfl]
    rw [ne_zero_iff_testBit, ne_zero_iff_testBit]
    simp only [testBit_without, testBit_foldl_or_map, Nat.testBit_and, testBit_ofArray_map, Nat.zero_testBit,
      Bool.false_or]
    constructor
    · rintro (⟨i, hi⟩ | ⟨n, hn⟩)
      · simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hi
        obtain ⟨⟨⟨⟨hd, hdom⟩, -⟩, hsm⟩, hx⟩ := hi
        cases hc : HandClass.all[i]? with
        | none => rw [testBit_fastMask_none _ hc] at hdom; cases hdom
        | some c =>
          obtain ⟨p, hp⟩ := exists_placement hc
          have un := unasked_of_splitMask hsm hd
          refine ⟨i, c, p, hc, hp, hd, by rwa [testBit_fastMask_some _ hc] at hdom, fun x hxm => ?_⟩
          rw [holdsAt_of_unasked _ hc (un x hxm), ← testBit_fastMask_some _ hc]
          have := hx x hxm
          simp only [hd, hsm] at this
          simpa using this
      · obtain ⟨⟨i, p⟩, hm, hf, hx⟩ := exists_of_getElem? o.offers ⟨n, hn⟩
        exact split_hand d o hm hf hx
    · rintro ⟨i, c, p, hc, hp, hd, hdom, hx⟩
      have hi : i < HandClass.all.size := (Array.getElem?_eq_some_iff.mp hc).1
      cases hsm : (Universe.refined d o).splitMask.testBit i
      · left
        refine ⟨i, ?_⟩
        have un := unasked_of_splitMask hsm hd
        rw [testBit_fastMask_some _ hc, hd, hdom, hsm]
        simp only [Bool.and_self, Bool.true_and, Bool.not_false, Bool.and_true, Bool.not_eq_true',
          List.any_eq_false, Bool.not_eq_true]
        intro x hxm
        rw [testBit_fastMask_some _ hc, ← holdsAt_of_unasked _ hc (un x hxm) p, hx x hxm]
      · right
        have hmem : (i, p) ∈ (Universe.refined d o).pairs :=
          (mem_refined_pairs d o i p).mpr ⟨⟨hi, hsm⟩, by rw [getElem!_of_some hc]; exact hp⟩
        obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hmem
        refine ⟨n, ?_⟩
        rw [hn]
        simp only [Option.map_some, Option.getD_some, getElem!_of_some hc, Mask.getD_toBits, decide_eq_true hi,
          Bool.true_and, Nat.testBit_and, hd, Bool.true_and, testBit_fastMask_some _ hc, hdom, Bool.not_eq_true',
          List.any_eq_false, Bool.not_eq_true, Bool.true_and]
        intro x hxm
        simp [hx x hxm]

theorem pick_none_iff {o : Offers} (hca : o.catchAll = none) {i : Nat} {c : HandClass}
    (hc : HandClass.all[i]? = some c) (dealable : Bool) (p : Placement) :
    System.pick o dealable i p = none ↔ ∀ x ∈ o.offers, x.needs.holdsAt c p = false := by
  simp only [System.pick, hc, Option.bind_some, System.pickClass, hca, Option.filter_none, Option.or_none]
  constructor
  · exact best_none Offer.beats_irrefl Offer.beats_trans
  · intro h
    cases hb : best (·.needs.holdsAt c p) Offer.beats o.offers with
    | none => rfl
    | some a =>
      have := (best_some Offer.beats_irrefl Offer.beats_trans hb)
      rw [h a this.1] at this
      cases this.2.1

/-- The `cover` check: some hand has no call at a position, exactly when it
has no bare `else` and some hand the deck allows, of its domain, at some
placement of its honours, takes no offer. -/
theorem coverGap_ne_zero (d : Nat) (o : Offers) :
    (coverGap d o != 0) = true ↔ o.catchAll = none ∧ ∃ i c p, HandClass.all[i]? = some c ∧
      p ∈ placements c ∧ d.testBit i = true ∧ o.domain.holds c = true ∧ System.pick o true i p = none := by
  cases hca : o.catchAll with
  | some x =>
    simp only [reduceCtorEq, false_and, iff_false]
    rw [coverGap, gapOf_catchAll (by simp [hca])]
    decide
  | none =>
    simp only [true_and]
    cases hr : o.refined
    · rw [coverGap_plain d o hr, hca]
      simp only [true_and]
      constructor
      · rintro ⟨i, c, hc, hd, hdom, hx⟩
        obtain ⟨p, hp⟩ := exists_placement hc
        refine ⟨i, c, p, hc, hp, hd, hdom, (pick_none_iff hca hc true p).mpr fun x hxm => ?_⟩
        have hpl : x.needs.hasPlaced = false := by
          have := List.any_eq_false.mp hr x hxm
          simpa using this
        rw [Constraint.holdsAt_of_hasPlaced hpl, ← Constraint.holdsAt_of_hasPlaced hpl c default]
        exact hx x hxm
      · rintro ⟨i, c, p, hc, -, hd, hdom, hn⟩
        refine ⟨i, c, hc, hd, hdom, fun x hxm => ?_⟩
        have hpl : x.needs.hasPlaced = false := by
          have := List.any_eq_false.mp hr x hxm
          simpa using this
        rw [Constraint.holdsAt_of_hasPlaced hpl, ← Constraint.holdsAt_of_hasPlaced hpl c p]
        exact (pick_none_iff hca hc true p).mp hn x hxm
    · rw [coverGap_refined d o hr, hca]
      simp only [true_and]
      constructor
      · rintro ⟨i, c, p, hc, hp, hd, hdom, hx⟩
        exact ⟨i, c, p, hc, hp, hd, hdom, (pick_none_iff hca hc true p).mpr hx⟩
      · rintro ⟨i, c, p, hc, hp, hd, hdom, hn⟩
        exact ⟨i, c, p, hc, hp, hd, hdom, (pick_none_iff hca hc true p).mp hn⟩

end Bid.Build
