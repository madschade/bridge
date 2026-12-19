import Bid.Build.Check

/-!
# The checks proved

In: `check`'s definitions. Out: theorems that its checks at a position report
exactly what they say.

- `cover` (`coverGap_ne_zero`): some hands have no call at a position exactly
  when it has no bare `else` and some hand the deck allows, of the first
  situation's domain, at some placement of its honours, takes no offer
  (`System.pick` gives none).
- Overlaps (`mem_overlaps`, `overlaps_sorted`): `overlaps` gives exactly the
  pairs of matches of equal priority that some hand fits both, with the hands
  they share, ordered by the first match, then the second.
- Dead rules (`has_takenAbove`, `chosen_iff`): `takenAbove` gives each match
  the hands of the matches of higher priority, and a rule is chosen exactly
  when some hand the seat can hold fits it and no match of higher priority.
  A position's uses are its matches', each chosen so (`check_uses`,
  `mem_usesOf`); its bare `else` is needed where it takes some hand
  (`check_bareElse`).
- `else` (`has_elseUnclaimed`, `has_elseAmbiguous`): an `else` is too narrow
  exactly when some hand the tiers above leave fits no match of its tier, and
  overlaps a sibling exactly when such a hand fits it and another match of its
  tier of priority not above its own.
- Errors (`check_error`): `check` reports an error where `cover` fails at a
  situation marked so, and where `overlaps` gives a pair.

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

theorem lift_split (u : Universe) (h m : Nat) (hu : u.dealable = some h) :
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

theorem mask_split (u : Universe) (k : Constraint) (h : Nat) (hu : u.dealable = some h)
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

theorem refined_dealable (d : Nat) (o : Offers) : (Universe.refined d o).dealable = some d := rfl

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
    rw [foldl_or_whole, foldl_or_split, lift_split _ d _ (refined_dealable d o)]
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

theorem Hands.or_and_ne (u v x : Hands) : ((u ||| v) &&& x != 0) = (u &&& x != 0 || v &&& x != 0) := by
  rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩; rcases x with ⟨x1, x2⟩
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Hands.bne_zero]
  show (u1 ||| v1) &&& x1 ≠ 0 ∨ (u2 ||| v2) &&& x2 ≠ 0 ↔ _
  rw [Nat.and_or_distrib_right, Nat.and_or_distrib_right]
  show _ ↔ (u1 &&& x1 ≠ 0 ∨ u2 &&& x2 ≠ 0) ∨ (v1 &&& x1 ≠ 0 ∨ v2 &&& x2 ≠ 0)
  simp only [ne_eq, Nat.or_eq_zero_iff]; omega

theorem Hands.zero_and (x : Hands) : ((0 : Hands) &&& x != 0) = false := by
  rcases x with ⟨x1, x2⟩
  show (Hands.mk (0 &&& x1) (0 &&& x2) != Hands.mk 0 0) = false
  simp [Nat.zero_and]; rfl

theorem lookup_filter_ne {β : Type} (l : List (Int × β)) {p q : Int} (h : q ≠ p) :
    (l.filter (·.1 != p)).lookup q = l.lookup q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨k, v⟩
    by_cases hk : k = p
    · subst hk
      have : (q == k) = false := by simp [h]
      simp [List.lookup_cons, this, ih]
    · have : (k != p) = true := by simp [hk]
      simp only [List.filter_cons, this, ↓reduceIte, List.lookup_cons, ih]

theorem forIn_push_if {α β : Type} (l : List α) (acc : Array β) (c : α → Bool) (g : α → β) :
    forIn (m := Id) l acc (fun x s => if c x = true then pure (.yield (s.push (g x))) else pure (.yield s)) =
      pure (acc ++ (l.filterMap fun x => if c x then some (g x) else none).toArray) := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    rw [List.forIn_cons]
    by_cases h : c a = true
    · simp only [h, ↓reduceIte, pure_bind]; rw [ih]; simp [h]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, pure_bind]; rw [ih]; simp [h]

/-- The pairs `overlaps` finds with the match `b` at `j`: each earlier match
of its priority that some hand fits as well. -/
def pairsWith (ms : List Match) (b : Match) (j : Nat) : List (Nat × Nat × Hands) :=
  (ms.take j).zipIdx.filterMap fun x =>
    if x.1.priority == b.priority && x.1.hands &&& b.hands != 0 then some (x.2, j, x.1.hands &&& b.hands) else none

/-- One match of `overlaps`'s loop: the hands of each priority so far, and the
pairs found. -/
def overlapStep (ms : List Match) (st : List (Int × Hands) × Array (Nat × Nat × Hands)) (x : Match × Nat) :
    List (Int × Hands) × Array (Nat × Nat × Hands) :=
  let u := (st.1.lookup x.1.priority).getD 0
  ((x.1.priority, u ||| x.1.hands) :: st.1.filter (·.1 != x.1.priority),
    if u &&& x.1.hands != 0 then st.2 ++ (pairsWith ms x.1 x.2).toArray else st.2)

theorem forIn_eq_foldl_of {α β : Type} (l : List α) (init : β) (f : α → β → Id (ForInStep β)) (g : β → α → β)
    (h : ∀ a b, f a b = pure (.yield (g b a))) : forIn l init f = pure (l.foldl g init) := by
  rw [show f = fun a b => pure (.yield (g b a)) from funext fun a => funext fun b => h a b]
  simp

theorem mem_zipIdx_take {L : List Match} {n : Nat} {x : Match × Nat} (h : x ∈ (L.take n).zipIdx) :
    x.2 < n ∧ L[x.2]? = some x.1 := by
  rw [List.mem_zipIdx_iff_getElem?, List.getElem?_take] at h
  split at h
  · exact ⟨by assumption, h⟩
  · cases h

theorem overlap_fold (L : List Match) (n : Nat) :
    ((L.take n).zipIdx.foldl (overlapStep L) ([], #[])).2.toList = (L.take n).zipIdx.flatMap (fun x => pairsWith L x.1 x.2) ∧
    ∀ i (a : Match), i < n → L[i]? = some a → ∀ x : Hands, (a.hands &&& x != 0) = true →
      ((((L.take n).zipIdx.foldl (overlapStep L) ([], #[])).1.lookup a.priority).getD 0 &&& x != 0) = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨ihA, ihB⟩ := ih
    cases hb : L[n]? with
    | none =>
      have : L.take (n + 1) = L.take n := by rw [List.take_add_one, hb]; simp
      rw [this]
      refine ⟨ihA, fun i a hi ha => ihB i a ?_ ha⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact h
      · subst h; rw [hb] at ha; cases ha
    | some b =>
      have ht : (L.take (n + 1)).zipIdx = (L.take n).zipIdx ++ [(b, n)] := by
        rw [List.take_add_one, hb, Option.toList_some, List.zipIdx_append, List.zipIdx_singleton]
        have : (L.take n).length = n := by
          rw [List.length_take]; apply Nat.min_eq_left
          exact Nat.le_of_lt (List.getElem?_eq_some_iff.mp hb).1
        rw [this, Nat.zero_add]
      rw [ht, List.foldl_append, List.flatMap_append]
      generalize hst : (L.take n).zipIdx.foldl (overlapStep L) ([], #[]) = st at ihA ihB
      simp only [List.foldl_cons, List.foldl_nil, overlapStep, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      constructor
      · split
        · simp [ihA]
        · rename_i hu
          rw [ihA]
          suffices hp : pairsWith L b n = [] by rw [hp, List.append_nil]
          unfold pairsWith
          rw [List.filterMap_eq_nil_iff]
          intro x hx
          obtain ⟨hxi, hxa⟩ := mem_zipIdx_take hx
          split
          · rename_i hc
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            have := ihB x.2 x.1 hxi hxa b.hands hc.2
            rw [hc.1] at this
            simp [this] at hu
          · rfl
      · intro i a hi ha x hx
        rw [List.lookup_cons]
        by_cases hp : a.priority = b.priority
        · rw [hp, beq_self_eq_true]
          simp only [Option.getD_some, Hands.or_and_ne, Bool.or_eq_true]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
          · left; rw [← hp]; exact ihB i a h ha x hx
          · subst h; rw [hb] at ha; cases ha; right; exact hx
        · have : (a.priority == b.priority) = false := by simp [hp]
          rw [this]
          simp only
          rw [lookup_filter_ne _ hp]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
          · exact ihB i a h ha x hx
          · subst h; rw [hb] at ha; cases ha; exact absurd rfl hp

theorem overlaps_eq (ms : Array Match) :
    overlaps ms = (ms.toList.zipIdx.flatMap fun x => pairsWith ms.toList x.1 x.2).toArray.mergeSort pairOrder := by
  unfold overlaps
  simp only [Id.run, forIn_push_if, pure_bind]
  rw [forIn_eq_foldl_of _ _ _ (overlapStep ms.toList) (fun a b => by simp only [overlapStep, pairsWith]; split <;> rfl)]
  have := (overlap_fold ms.toList ms.toList.length).1
  rw [List.take_length] at this
  rw [pure_bind, ← this]
  rfl

/-- `overlaps` gives exactly the pairs of matches of equal priority that some
hand fits both, with the hands they share: `i` before `j`. -/
theorem mem_overlaps (ms : Array Match) (i j : Nat) (h : Hands) :
    (i, j, h) ∈ overlaps ms ↔ i < j ∧ ∃ a b, ms[i]? = some a ∧ ms[j]? = some b ∧ a.priority = b.priority ∧
      h = a.hands &&& b.hands ∧ (h != 0) = true := by
  rw [overlaps_eq, Array.mem_mergeSort, List.mem_toArray, List.mem_flatMap]
  constructor
  · rintro ⟨⟨b, j'⟩, hb, hm⟩
    rw [List.mem_zipIdx_iff_getElem?] at hb
    unfold pairsWith at hm
    rw [List.mem_filterMap] at hm
    obtain ⟨⟨a, i'⟩, ha, he⟩ := hm
    obtain ⟨hi, ha⟩ := mem_zipIdx_take ha
    split at he
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact ⟨hi, a, b, by simpa using ha, by simpa using hb, hc.1, rfl, hc.2⟩
    · cases he
  · rintro ⟨hij, a, b, ha, hb, hp, rfl, hne⟩
    refine ⟨(b, j), by rw [List.mem_zipIdx_iff_getElem?]; simpa using hb, ?_⟩
    unfold pairsWith
    rw [List.mem_filterMap]
    refine ⟨(a, i), ?_, ?_⟩
    · rw [List.mem_zipIdx_iff_getElem?, List.getElem?_take]; simpa [hij] using ha
    · simp [hp, hne]

/-- `overlaps` gives its pairs in order: by the first, then the second. -/
theorem overlaps_sorted (ms : Array Match) : (overlaps ms).toList.Pairwise (pairOrder · ·) := by
  rw [overlaps_eq]
  apply Array.pairwise_mergeSort
  · intro a b c hab hbc
    simp only [pairOrder, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at *
    omega
  · intro a b
    simp only [pairOrder, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    omega

/-- Whether hand `i` is in `h`: of the whole classes, or of the split ones. -/
def Hands.has (h : Hands) : Bool → Nat → Bool
  | false, i => h.whole.testBit i
  | true, i => h.split.testBit i

@[simp] theorem Hands.has_or (a b : Hands) (s : Bool) (i : Nat) : (a ||| b).has s i = (a.has s i || b.has s i) := by
  cases s <;> exact Nat.testBit_or ..

@[simp] theorem Hands.has_and (a b : Hands) (s : Bool) (i : Nat) : (a &&& b).has s i = (a.has s i && b.has s i) := by
  cases s <;> exact Nat.testBit_and ..

@[simp] theorem Hands.has_without (a b : Hands) (s : Bool) (i : Nat) :
    (a.without b).has s i = (a.has s i && !b.has s i) := by
  cases s <;> exact testBit_without ..

@[simp] theorem Hands.has_zero (s : Bool) (i : Nat) : (0 : Hands).has s i = false := by
  cases s <;> exact Nat.zero_testBit i

theorem Hands.ne_zero_iff (h : Hands) : (h != 0) = true ↔ ∃ s i, h.has s i = true := by
  rw [Hands.bne_zero]
  constructor
  · rintro (h | h)
    · obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero h; exact ⟨false, i, hi⟩
    · obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero h; exact ⟨true, i, hi⟩
  · rintro ⟨s, i, hi⟩
    cases s
    · left; intro h0; simp [Hands.has, h0] at hi
    · right; intro h0; simp [Hands.has, h0] at hi

theorem has_foldl_prio (l : List Match) (p : Int) (acc : Hands) (s : Bool) (i : Nat) :
    (l.foldl (fun a m => if m.priority == p then a ||| m.hands else a) acc).has s i = true ↔
      acc.has s i = true ∨ ∃ m ∈ l, m.priority = p ∧ m.hands.has s i = true := by
  induction l generalizing acc with
  | nil => simp
  | cons m l ih =>
    rw [List.foldl_cons, ih]
    by_cases hm : m.priority = p
    · simp only [hm, beq_self_eq_true, ↓reduceIte, Hands.has_or, Bool.or_eq_true, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨m', hm', hp, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨m, Or.inl rfl, hm, h⟩
        · exact Or.inr ⟨m', Or.inr hm', hp, h⟩
      · rintro (h | ⟨m', rfl | hm', hp, h⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨m', hm', hp, h⟩
    · have : (m.priority == p) = false := by simp [hm]
      simp only [this, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      constructor
      · rintro (h | ⟨m', hm', hp, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨m', Or.inr hm', hp, h⟩
      · rintro (h | ⟨m', rfl | hm', hp, h⟩)
        · exact Or.inl h
        · exact absurd hp hm
        · exact Or.inr ⟨m', hm', hp, h⟩

theorem takeWhile_desc {l : List Int} (hl : l.Pairwise (· ≥ ·)) {p : Int} (hp : p ∈ l) (q : Int) :
    q ∈ l.takeWhile (· != p) ↔ q ∈ l ∧ p < q := by
  induction l with
  | nil => cases hp
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    by_cases ha : a = p
    · subst ha
      simp only [List.takeWhile_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_iff,
        List.mem_cons, not_and]
      rintro (rfl | h)
      · omega
      · have := hl.1 q h; omega
    · have hne : (a != p) = true := by simp [ha]
      have hp' : p ∈ l := by
        rcases List.mem_cons.mp hp with h | h
        · exact absurd h.symm ha
        · exact h
      have hap : p < a := by have := hl.1 p hp'; omega
      simp only [List.takeWhile_cons, hne, ↓reduceIte, List.mem_cons, ih hl.2 hp']
      constructor
      · rintro (rfl | ⟨h, h'⟩)
        · exact ⟨Or.inl rfl, hap⟩
        · exact ⟨Or.inr h, h'⟩
      · rintro ⟨rfl | h, h'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h'⟩

/-- One priority of `takenAbove`'s loop: the hands above it recorded, its
matches' hands added. -/
def aboveStep (ms : Array Match) (st : List (Int × Hands) × Hands) (p : Int) : List (Int × Hands) × Hands :=
  (st.1 ++ [(p, st.2)], ms.foldl (fun a m => if m.priority == p then a ||| m.hands else a) st.2)

theorem aboveStep_prefix (ms : Array Match) (Q : List Int) (st : List (Int × Hands) × Hands) :
    ∃ rest, (Q.foldl (aboveStep ms) st).1 = st.1 ++ rest := by
  induction Q generalizing st with
  | nil => exact ⟨[], by simp⟩
  | cons q Q ih =>
    obtain ⟨rest, h⟩ := ih (aboveStep ms st q)
    exact ⟨[(q, st.2)] ++ rest, by rw [List.foldl_cons, h]; simp [aboveStep]⟩

theorem aboveStep_lookup (ms : Array Match) (Q : List Int) (st : List (Int × Hands) × Hands) {p : Int}
    (hn : st.1.lookup p = none) (hp : p ∈ Q) :
    ∃ v, (Q.foldl (aboveStep ms) st).1.lookup p = some v ∧ ∀ s i, v.has s i = true ↔
      st.2.has s i = true ∨ ∃ m ∈ ms.toList, m.priority ∈ Q.takeWhile (· != p) ∧ m.hands.has s i = true := by
  induction Q generalizing st with
  | nil => cases hp
  | cons q Q ih =>
    rw [List.foldl_cons]
    by_cases hq : q = p
    · subst hq
      obtain ⟨rest, h⟩ := aboveStep_prefix ms Q (aboveStep ms st q)
      refine ⟨st.2, ?_, fun s i => ?_⟩
      · rw [h]; simp [aboveStep, List.lookup_append, hn]
      · simp
    · have hp' : p ∈ Q := by
        rcases List.mem_cons.mp hp with h | h
        · exact absurd h.symm hq
        · exact h
      have hn' : (aboveStep ms st q).1.lookup p = none := by
        have : (p == q) = false := by simp [Ne.symm hq]
        simp [aboveStep, List.lookup_append, hn, List.lookup_cons, this]
      obtain ⟨v, hv, hvs⟩ := ih (aboveStep ms st q) hn' hp'
      refine ⟨v, hv, fun s i => ?_⟩
      have hne : (q != p) = true := by simp [hq]
      rw [hvs, aboveStep, ← Array.foldl_toList, has_foldl_prio]
      simp only [List.takeWhile_cons, hne, ↓reduceIte, List.mem_cons]
      constructor
      · rintro ((h | ⟨m, hm, rfl, h⟩) | ⟨m, hm, hq', h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨m, hm, Or.inl rfl, h⟩
        · exact Or.inr ⟨m, hm, Or.inr hq', h⟩
      · rintro (h | ⟨m, hm, rfl | hq', h⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ⟨m, hm, rfl, h⟩)
        · exact Or.inr ⟨m, hm, hq', h⟩

/-- `takenAbove` gives each match the hands of the matches of higher
priority. -/
theorem has_takenAbove (ms : Array Match) {k : Nat} {m : Match} (hk : ms[k]? = some m) (s : Bool) (i : Nat) :
    ((takenAbove ms).getD k 0).has s i = true ↔ ∃ o ∈ ms.toList, m.priority < o.priority ∧ o.hands.has s i = true := by
  unfold takenAbove
  simp only [Id.run]
  rw [forIn_eq_foldl_of _ _ _ (aboveStep ms) (by intros; rfl), pure_bind]
  have hord : ((ms.toList.map (·.priority)).eraseDups.mergeSort fun a b => decide (a ≥ b)).Pairwise (· ≥ ·) := by
    have := List.pairwise_mergeSort (le := fun a b : Int => decide (a ≥ b)) (by intro a b c h1 h2; simp at *; omega)
      (by intro a b; simp; omega) (ms.toList.map (·.priority)).eraseDups
    simpa using this
  have hmem : m.priority ∈ (ms.toList.map (·.priority)).eraseDups.mergeSort fun a b => decide (a ≥ b) := by
    rw [List.mem_mergeSort, List.mem_eraseDups, List.mem_map]
    exact ⟨m, List.mem_of_getElem? (by simpa using hk), rfl⟩
  obtain ⟨v, hv, hvs⟩ := aboveStep_lookup ms _ ([], 0) (by rfl) hmem
  simp only [Array.getD_eq_getD_getElem?]
  change (((Array.map _ ms)[k]?).getD (0 : Hands)).has s i = true ↔ _
  simp only [Array.getElem?_map, hk, Option.map_some, Option.getD_some]
  rw [hv, Option.getD_some, hvs]
  simp only [Hands.has_zero, Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨o, ho, hq, h⟩
    exact ⟨o, ho, ((takeWhile_desc hord hmem _).mp hq).2, h⟩
  · rintro ⟨o, ho, hlt, h⟩
    refine ⟨o, ho, (takeWhile_desc hord hmem _).mpr ⟨?_, hlt⟩, h⟩
    rw [List.mem_mergeSort, List.mem_eraseDups, List.mem_map]
    exact ⟨o, ho, rfl⟩

/-- A rule is chosen at a position exactly when some hand the seat can hold
fits it and fits no match of higher priority. -/
theorem chosen_iff (ms : Array Match) {k : Nat} {m : Match} (hk : ms[k]? = some m) (dealable : Hands) :
    m.chosen ((takenAbove ms).getD k 0) dealable = true ↔ ∃ s i, m.hands.has s i = true ∧ dealable.has s i = true ∧
      ∀ o ∈ ms.toList, m.priority < o.priority → o.hands.has s i = false := by
  rw [Match.chosen, Hands.ne_zero_iff]
  apply exists_congr; intro s; apply exists_congr; intro i
  simp only [Hands.has_and, Hands.has_without, Bool.and_eq_true, Bool.not_eq_true']
  rw [← Bool.not_eq_true, has_takenAbove ms hk]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h3, fun o ho hlt => by
      cases h : o.hands.has s i
      · rfl
      · exact absurd ⟨o, ho, hlt, h⟩ h2⟩
  · rintro ⟨h1, h3, h⟩
    refine ⟨⟨h1, fun ⟨o, ho, hlt, ho'⟩ => ?_⟩, h3⟩
    rw [h o ho hlt] at ho'; cases ho'

/-- One match of `siblings`'s loop. -/
def siblingStep (k : Nat) (p : Int) (st : Hands × Hands) (x : Match × Nat) : Hands × Hands :=
  if x.2 == k then st else if x.1.priority > p then (st.1, st.2 ||| x.1.hands) else (st.1 ||| x.1.hands, st.2)

theorem siblingStep_fold (k : Nat) (p : Int) (l : List (Match × Nat)) (st : Hands × Hands) (s : Bool) (i : Nat) :
    ((l.foldl (siblingStep k p) st).1.has s i = true ↔
      st.1.has s i = true ∨ ∃ x ∈ l, x.2 ≠ k ∧ x.1.priority ≤ p ∧ x.1.hands.has s i = true) ∧
    ((l.foldl (siblingStep k p) st).2.has s i = true ↔
      st.2.has s i = true ∨ ∃ x ∈ l, x.2 ≠ k ∧ p < x.1.priority ∧ x.1.hands.has s i = true) := by
  induction l generalizing st with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, (ih _).1, (ih _).2]
    unfold siblingStep
    by_cases hk : x.2 = k
    · simp only [hk, beq_self_eq_true, ↓reduceIte, List.mem_cons]
      constructor <;> constructor
      all_goals first
        | (rintro (h | ⟨y, hy, h⟩); exact Or.inl h; exact Or.inr ⟨y, Or.inr hy, h⟩)
        | (rintro (h | ⟨y, rfl | hy, h⟩); exact Or.inl h; exact absurd hk h.1; exact Or.inr ⟨y, hy, h⟩)
    · have hk' : (x.2 == k) = false := by simp [hk]
      by_cases hp : x.1.priority > p
      · simp only [hk', hp, Bool.false_eq_true, ↓reduceIte, Hands.has_or, Bool.or_eq_true, List.mem_cons]
        constructor <;> constructor
        · rintro (h | ⟨y, hy, h⟩); exact Or.inl h; exact Or.inr ⟨y, Or.inr hy, h⟩
        · rintro (h | ⟨y, rfl | hy, h⟩); exact Or.inl h; exact absurd hp (by omega); exact Or.inr ⟨y, hy, h⟩
        · rintro ((h | h) | ⟨y, hy, h⟩); exact Or.inl h; exact Or.inr ⟨x, Or.inl rfl, hk, hp, h⟩
          exact Or.inr ⟨y, Or.inr hy, h⟩
        · rintro (h | ⟨y, rfl | hy, h⟩); exact Or.inl (Or.inl h); exact Or.inl (Or.inr h.2.2)
          exact Or.inr ⟨y, hy, h⟩
      · simp only [hk', hp, Bool.false_eq_true, ↓reduceIte, Hands.has_or, Bool.or_eq_true, List.mem_cons]
        constructor <;> constructor
        · rintro ((h | h) | ⟨y, hy, h⟩); exact Or.inl h; exact Or.inr ⟨x, Or.inl rfl, hk, by omega, h⟩
          exact Or.inr ⟨y, Or.inr hy, h⟩
        · rintro (h | ⟨y, rfl | hy, h⟩); exact Or.inl (Or.inl h); exact Or.inl (Or.inr h.2.2)
          exact Or.inr ⟨y, hy, h⟩
        · rintro (h | ⟨y, hy, h⟩); exact Or.inl h; exact Or.inr ⟨y, Or.inr hy, h⟩
        · rintro (h | ⟨y, rfl | hy, h⟩); exact Or.inl h; exact absurd h.2.1 (by omega); exact Or.inr ⟨y, hy, h⟩

theorem siblings_eq (tier : Array Match) (k : Nat) (p : Int) :
    siblings tier k p = tier.toList.zipIdx.foldl (siblingStep k p) (0, 0) := by
  unfold siblings
  simp only [Id.run]
  rw [forIn_eq_foldl_of _ _ _ (siblingStep k p) (by intros; simp only [siblingStep]; split <;> (try split) <;> rfl)]
  rfl

theorem has_siblings (tier : Array Match) (k : Nat) (p : Int) (s : Bool) (i : Nat) :
    ((siblings tier k p).1.has s i = true ↔
      ∃ (j : Nat) (o : Match), j ≠ k ∧ tier[j]? = some o ∧ o.priority ≤ p ∧ o.hands.has s i = true) ∧
    ((siblings tier k p).2.has s i = true ↔
      ∃ (j : Nat) (o : Match), j ≠ k ∧ tier[j]? = some o ∧ p < o.priority ∧ o.hands.has s i = true) := by
  rw [siblings_eq, (siblingStep_fold _ _ _ _ s i).1, (siblingStep_fold _ _ _ _ s i).2]
  simp only [Hands.has_zero, Bool.false_eq_true, false_or]
  constructor <;> constructor
  all_goals first
    | (rintro ⟨⟨o, j⟩, hx, h⟩
       rw [List.mem_zipIdx_iff_getElem?, Array.getElem?_toList] at hx
       exact ⟨j, o, h.1, hx, h.2⟩)
    | (rintro ⟨j, o, hj, hx, h⟩
       exact ⟨(o, j), by rw [List.mem_zipIdx_iff_getElem?, Array.getElem?_toList]; exact hx, hj, h⟩)

/-- An `else` is too narrow exactly when some hand the tiers above leave fits
no match of its tier. -/
theorem has_elseUnclaimed (tier : Array Match) (left : Hands) {k : Nat} {m : Match} (hk : tier[k]? = some m)
    (s : Bool) (i : Nat) :
    (elseUnclaimed left m (siblings tier k m.priority)).has s i = true ↔
      left.has s i = true ∧ ∀ (j : Nat) (o : Match), tier[j]? = some o → o.hands.has s i = false := by
  unfold elseUnclaimed
  simp only [Hands.has_without, Hands.has_or, Hands.has_and, Bool.and_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, Bool.or_eq_true, not_or]
  rw [(has_siblings tier k m.priority s i).1, (has_siblings tier k m.priority s i).2]
  constructor
  · rintro ⟨hl, ⟨hm, hp⟩, hb⟩
    refine ⟨hl, fun j o hj h => ?_⟩
    by_cases hjk : j = k
    · subst hjk; rw [hk] at hj; cases hj; exact hm ⟨h, hl⟩
    · by_cases hpo : m.priority < o.priority
      · exact hb ⟨j, o, hjk, hj, hpo, h⟩
      · exact hp ⟨j, o, hjk, hj, by omega, h⟩
  · rintro ⟨hl, h⟩
    exact ⟨hl, ⟨fun hm => h k m hk hm.1, fun ⟨j, o, _, hj, _, ho⟩ => h j o hj ho⟩,
      fun ⟨j, o, _, hj, _, ho⟩ => h j o hj ho⟩

/-- An `else` overlaps a sibling exactly when some hand the tiers above leave
fits it and another match of its tier whose priority is not above its own. -/
theorem has_elseAmbiguous (tier : Array Match) (left : Hands) (k : Nat) (m : Match) (s : Bool) (i : Nat) :
    (elseAmbiguous left m (siblings tier k m.priority)).has s i = true ↔ m.hands.has s i = true ∧ left.has s i = true ∧
      ∃ (j : Nat) (o : Match), j ≠ k ∧ tier[j]? = some o ∧ o.priority ≤ m.priority ∧ o.hands.has s i = true := by
  unfold elseAmbiguous
  simp only [Hands.has_and, Bool.and_eq_true]
  rw [(has_siblings tier k m.priority s i).1, and_assoc]

/-- A position's uses are its matches' (`mem_usesOf`). -/
theorem check_uses {dealable : Nat} {ts : List Situation} (h : ts ≠ []) (o : Offers) (n : Array System.Notice) :
    (check dealable ts o n).uses = usesOf (matchesOf dealable ts o) ((universeOf dealable o).lift dealable) := by
  cases ts with
  | nil => exact absurd rfl h
  | cons t ts =>
    unfold check
    simp only [List.head?_cons, Id.run, bind, pure]
    split
    · split <;> rfl
    · rfl

/-- A position's bare `else`: needed where it takes some hand. -/
theorem check_bareElse {dealable : Nat} {ts : List Situation} (h : ts ≠ []) (o : Offers) (n : Array System.Notice) :
    (check dealable ts o n).bareElse = o.catchAll.map fun x => (x.rule.loc, x.call, elseGap dealable o != 0) := by
  cases ts with
  | nil => exact absurd rfl h
  | cons t ts =>
    unfold check
    simp only [List.head?_cons, Id.run, bind, pure]
    split
    · split <;> rfl
    · rfl

/-- Each match's use, and only those: at the match's rule, chosen as
`Match.chosen` says (`chosen_iff`). -/
theorem mem_usesOf {ms : Array Match} {dealable : Hands} {u : Use} :
    u ∈ usesOf ms dealable ↔ ∃ (k : Nat) (m : Match), ms[k]? = some m ∧ u.loc = m.offer.rule.loc ∧ u.call = m.offer.call ∧
      u.chosen = m.chosen ((takenAbove ms).getD k 0) dealable ∧
      u.takenBy = (if m.chosen ((takenAbove ms).getD k 0) dealable then [] else
        (ms.toList.filter fun o => o.priority > m.priority && o.hands &&& m.hands &&& dealable != 0).map
          (·.offer.call.segment)) := by
  simp only [usesOf, List.mem_toArray, List.mem_map, Prod.exists, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨m, k, hk, rfl⟩
    exact ⟨k, m, by simpa using hk, rfl, rfl, rfl, rfl⟩
  · rintro ⟨k, m, hk, h1, h2, h3, h4⟩
    refine ⟨m, k, by simpa using hk, ?_⟩
    cases u; simp_all

theorem offerMatches_getElem? (d : Nat) (o : Offers) {k : Nat} {x : Offer} (hk : o.offers[k]? = some x) :
    (offerMatches d o)[k]? =
      some { offer := x, priority := x.rule.priority - tierStep * x.tier, hands := (universeOf d o).mask x.needs } := by
  simp [offerMatches, masksOf, List.getElem?_zip_eq_some, hk]
  exact ⟨x, _, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩

/-- The match of the offer at index `k`: the offer, its priority as the checks
rank it, and its hands. -/
theorem matchesOf_getElem? (d : Nat) (ts : List Situation) (o : Offers) {k : Nat} {x : Offer}
    (hk : o.offers[k]? = some x) :
    (matchesOf d ts o)[k]? =
      some { offer := x, priority := x.rule.priority - tierStep * x.tier, hands := (universeOf d o).mask x.needs } := by
  have h := offerMatches_getElem? d o hk
  have hlt : k < (offerMatches d o).size := by
    rcases Array.getElem?_eq_some_iff.mp h with ⟨hlt, -⟩; exact hlt
  unfold matchesOf
  split
  · split
    · rw [Array.getElem?_push_lt hlt, ← Array.getElem?_eq_getElem]; exact h
    · exact h
  · exact h
/-- A hand of class `i`, at placement `p`, has one place in a position's
universe: every offer's hands hold it exactly when its needs hold of the hand. -/
theorem hand_slot (d : Nat) (o : Offers) {i : Nat} {c : HandClass} (hc : HandClass.all[i]? = some c)
    {p : Placement} (hp : p ∈ placements c) (hd : d.testBit i = true) :
    ∃ sb j, ∀ y ∈ o.offers, ((universeOf d o).mask y.needs).has sb j = y.needs.holdsAt c p := by
  have hi : i < HandClass.all.size := (Array.getElem?_eq_some_iff.mp hc).1
  cases hr : o.refined
  · have hu : universeOf d o = {} := by simp [universeOf, hr]
    refine ⟨false, i, fun y hy => ?_⟩
    have hpl : y.needs.hasPlaced = false := by simpa using List.any_eq_false.mp hr y hy
    rw [hu, Constraint.holdsAt_of_hasPlaced hpl]
    exact testBit_fastMask_some _ hc
  · have hu : universeOf d o = Universe.refined d o := by simp [universeOf, hr]
    rw [hu]
    cases hsm : (Universe.refined d o).splitMask.testBit i
    · refine ⟨false, i, fun y hy => ?_⟩
      have un := unasked_of_splitMask hsm hd
      show (without (y.needs.fastMask &&& d) (Universe.refined d o).splitMask).testBit i = _
      rw [testBit_without, Nat.testBit_and, testBit_fastMask_some _ hc, hd, hsm,
        holdsAt_of_unasked _ hc (un y hy) p]
      simp
    · have hmem : (i, p) ∈ (Universe.refined d o).pairs :=
        (mem_refined_pairs d o i p).mpr ⟨⟨hi, hsm⟩, by rw [getElem!_of_some hc]; exact hp⟩
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hmem
      refine ⟨true, n, fun y _ => ?_⟩
      show ((Universe.refined d o).mask y.needs).split.testBit n = _
      rw [mask_split _ y.needs d rfl (refined_split_lt d o), testBit_ofArray_map, hn]
      simp [getElem!_of_some hc]

/-- What each step of a loop keeps holds after it. -/
theorem forIn_inv {α β : Type} (l : List α) (f : α → β → Id (ForInStep β)) (P : β → Prop)
    (hf : ∀ x ∈ l, ∀ b, P b → P (f x b).run.value) (b : β) (hb : P b) : P (forIn l b f).run := by
  induction l generalizing b with
  | nil => exact hb
  | cons y l ih =>
    rw [List.forIn_cons]
    have hy := hf y (List.mem_cons_self ..) b hb
    simp only [Id.run, bind] at hy ⊢
    generalize f y b = r at hy ⊢
    cases r with
    | done b' => exact hy
    | yield b' => exact ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)) b' hy

/-- What one step of a loop that never stops early makes, and every step
keeps, holds after it. -/
theorem forIn_hit {α β : Type} (l : List α) (f : α → β → Id (ForInStep β)) (Q : β → Prop)
    (hy : ∀ x b, ∃ b', f x b = .yield b') (hq : ∀ x ∈ l, ∀ b, Q b → Q (f x b).run.value)
    {x : α} (hx : x ∈ l) (hx' : ∀ b, Q (f x b).run.value) (b : β) : Q (forIn l b f).run := by
  induction l generalizing b with
  | nil => cases hx
  | cons y l ih =>
    rw [List.forIn_cons]
    obtain ⟨b', hb'⟩ := hy y b
    simp only [Id.run, bind] at hx' ⊢
    rw [hb']
    rcases List.mem_cons.mp hx with rfl | hx
    · have := hx' b
      rw [hb'] at this
      exact forIn_inv l f Q (fun z hz => hq z (List.mem_cons_of_mem _ hz)) b' this
    · exact ih (fun z hz => hq z (List.mem_cons_of_mem _ hz)) hx b'

/-- `check` reports an error where `cover` fails at a situation marked so, and
where two matches of one priority take some hand alike. -/
theorem check_error {dealable : Nat} {ts : List Situation} (h : ts ≠ []) (o : Offers) (n : Array System.Notice)
    (hc : ((coverGap dealable o != 0) = true ∧ ∃ c, (ts.take 2).find? (·.cover) = some c) ∨
      ∃ x, x ∈ overlaps (matchesOf dealable ts o)) :
    ∃ dg ∈ (check dealable ts o n).diagnostics, dg.level = .error := by
  cases ts with
  | nil => exact absurd rfl h
  | cons t ts =>
    unfold check
    simp only [List.head?_cons, Id.run, bind, pure]
    have hcover : coverGap dealable o = gapOf o (reachableOf dealable o) (masksOf dealable o) := rfl
    rw [hcover] at hc
    split
    · split
      · rename_i hn
        (try dsimp only); rw [← Array.forIn_toList]
        rcases hc with ⟨-, c, hcf⟩ | ⟨x, hx⟩
        · rw [hcf] at hn; cases hn
        · apply forIn_hit (Q := fun s : Checked => ∃ dg ∈ s.diagnostics, dg.level = .error) (x := x)
          · intro x b; (try dsimp only); split <;> (try split) <;> exact ⟨_, rfl⟩
          · intro y _ b hb
            try dsimp only
            split <;> (try split) <;> dsimp only [ForInStep.value]
            · obtain ⟨dg, hdg, hl⟩ := hb; exact ⟨dg, Array.mem_push_of_mem _ hdg, hl⟩
            all_goals exact hb
          · exact Array.mem_toList_iff.mpr hx
          · intro b
            obtain ⟨-, a, b', ha, hb, -⟩ := (mem_overlaps _ _ _ _).mp hx
            try dsimp only
            simp only [ha, hb, ForInStep.value]
            exact ⟨_, Array.mem_push_self, rfl⟩
      · (try dsimp only); rw [← Array.forIn_toList]
        rcases hc with ⟨-, c, hcf⟩ | ⟨x, hx⟩
        · apply forIn_inv (P := fun s : Checked => ∃ dg ∈ s.diagnostics, dg.level = .error)
          · intro y _ b hb
            try dsimp only
            split <;> (try split) <;> dsimp only [ForInStep.value]
            · obtain ⟨dg, hdg, hl⟩ := hb; exact ⟨dg, Array.mem_push_of_mem _ hdg, hl⟩
            all_goals exact hb
          · simp only [Std.Legacy.Range.forIn_eq_forIn_range']
            apply forIn_inv (P := fun p : Checked × Hands => ∃ dg ∈ p.1.diagnostics, dg.level = .error)
            · intro y _ b hb
              obtain ⟨dg, hdg, hl⟩ := hb
              exact ⟨dg, Array.mem_append_left _ hdg, hl⟩
            · exact ⟨_, Array.mem_push_self, rfl⟩
        · apply forIn_hit (Q := fun s : Checked => ∃ dg ∈ s.diagnostics, dg.level = .error) (x := x)
          · intro x b; (try dsimp only); split <;> (try split) <;> exact ⟨_, rfl⟩
          · intro y _ b hb
            try dsimp only
            split <;> (try split) <;> dsimp only [ForInStep.value]
            · obtain ⟨dg, hdg, hl⟩ := hb; exact ⟨dg, Array.mem_push_of_mem _ hdg, hl⟩
            all_goals exact hb
          · exact Array.mem_toList_iff.mpr hx
          · intro b
            obtain ⟨-, a, b', ha, hb, -⟩ := (mem_overlaps _ _ _ _).mp hx
            try dsimp only
            simp only [ha, hb, ForInStep.value]
            exact ⟨_, Array.mem_push_self, rfl⟩
    · rename_i hg
      (try dsimp only); rw [← Array.forIn_toList]
      rcases hc with ⟨hg', c, hcf⟩ | ⟨x, hx⟩
      · exact absurd hg' hg
      · apply forIn_hit (Q := fun s : Checked => ∃ dg ∈ s.diagnostics, dg.level = .error) (x := x)
        · intro x b; (try dsimp only); split <;> (try split) <;> exact ⟨_, rfl⟩
        · intro y _ b hb
          try dsimp only
          split <;> (try split) <;> dsimp only [ForInStep.value]
          · obtain ⟨dg, hdg, hl⟩ := hb; exact ⟨dg, Array.mem_push_of_mem _ hdg, hl⟩
          all_goals exact hb
        · exact Array.mem_toList_iff.mpr hx
        · intro b
          obtain ⟨-, a, b', ha, hb, -⟩ := (mem_overlaps _ _ _ _).mp hx
          try dsimp only
          simp only [ha, hb, ForInStep.value]
          exact ⟨_, Array.mem_push_self, rfl⟩

end Bid.Build
