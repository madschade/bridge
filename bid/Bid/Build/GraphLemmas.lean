import Bid.Build.ShareLemmas

/-!
The walk proved (`Bid.Build.walkFrom`, `nodesFrom`): given, for each position
asked for, the expansion of a position of its slot (`FetchOk`), and a system
whose guards have no literal list of names (`System.noNames`):

- `walkWith_spec`: every slot the walk works out has its checks reported and
  the slots after it worked out (`Good`), and every position the walk can go
  to from the root (`Walked`) has its slot worked out.
- `walkWith_checks`: the checks of every position the walk can go to are
  reported.
- `walkWith_reports`: so the checks of the root and of every position the
  walk can go to are in the graph's diagnostics, by level, message and place:
  every key the walk reports is of a diagnostic in its graph (`DiagOk`).
- `walkWith_neverChosen`, `walkWith_neverNeeded`: the end-of-run report names
  a rule as never chosen exactly when the root or some position the walk goes
  to offers it and none chooses it, and a bare `else` as never needed exactly
  when one of them has it and none needs it. The records keep one entry per
  location (`Records.Inv`, `Records.note_spec`).

`walkWith` is the walk `build` runs, its expansions from `f` in `Id`; `build`
takes them from the pool (`fetchFrom`), which keeps the first position queued
in each slot. `fetchOk_expandAt`: expansions worked out at the position asked
for meet `FetchOk`.
-/

namespace Bid.Build

namespace Records

section Tables
variable {α : Type} (key : α → String) (flag : α → Bool)

/-- A table of entries, one per location, and where each location's entry is. -/
def TInv (arr : Array α) (m : Std.HashMap String Nat) : Prop :=
  (arr.toList.map key).Nodup ∧ (∀ k i, m[k]? = some i → ∃ h : i < arr.size, key arr[i] = k) ∧
    ∀ k, m[k]? = none → ∀ x ∈ arr, key x ≠ k

/-- Some entry is at `k`. -/
def THas (arr : Array α) (k : String) : Prop := ∃ x ∈ arr, key x = k
/-- Some entry at `k` has its flag. -/
def TFlag (arr : Array α) (k : String) : Prop := ∃ x ∈ arr, key x = k ∧ flag x = true

theorem tinv_push {arr : Array α} {m : Std.HashMap String Nat} (h : TInv key arr m) (e : α)
    (hn : ∀ x ∈ arr, key x ≠ key e) : TInv key (arr.push e) (m.insert (key e) arr.size) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, fun k i hk => ?_, fun k hk x hx => ?_⟩
  · simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
    exact List.nodup_append.mpr ⟨h1, by simp, fun a ha b hb => by
      simp at hb; subst hb; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha; exact hn y (Array.mem_toList_iff.mp hy)⟩
  · rw [Std.HashMap.getElem?_insert] at hk
    split at hk
    · rename_i he; simp only [Option.some.injEq] at hk; subst hk
      exact ⟨by simp, by simp; exact eq_of_beq he⟩
    · obtain ⟨hi, hki⟩ := h2 k i hk
      exact ⟨by simp; omega, by rw [Array.getElem_push_lt hi]; exact hki⟩
  · rw [Std.HashMap.getElem?_insert] at hk
    split at hk
    · cases hk
    · rename_i he
      rcases Array.mem_push.mp hx with hx | rfl
      · exact h3 k hk x hx
      · intro hk'; exact he (by simp [hk'])

theorem mem_modify {arr : Array α} {i : Nat} {g : α → α} {y : α} :
    y ∈ arr.modify i g ↔ ∃ j, ∃ h : j < arr.size, y = if i = j then g arr[j] else arr[j] := by
  rw [Array.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j, by simpa using hj, ?_⟩
    rw [Array.getElem_modify]
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, by simpa using hj, by rw [Array.getElem_modify]⟩

theorem tinv_modify {arr : Array α} {m : Std.HashMap String Nat} (h : TInv key arr m) (i : Nat) (g : α → α)
    (hg : ∀ x, key (g x) = key x) : TInv key (arr.modify i g) m := by
  obtain ⟨h1, h2, h3⟩ := h
  have hmap : (arr.modify i g).toList.map key = arr.toList.map key := by
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    simp only [List.getElem_map, Array.getElem_toList, Array.getElem_modify]
    split <;> simp [hg]
  refine ⟨hmap ▸ h1, fun k j hk => ?_, fun k hk x hx => ?_⟩
  · obtain ⟨hj, hkj⟩ := h2 k j hk
    exact ⟨by simpa using hj, by rw [Array.getElem_modify]; split <;> simp [hg, hkj]⟩
  · obtain ⟨j, hj, rfl⟩ := mem_modify.mp hx
    split
    · rw [hg]; exact h3 k hk _ (Array.getElem_mem hj)
    · exact h3 k hk _ (Array.getElem_mem hj)

theorem thas_modify {arr : Array α} (i : Nat) (g : α → α) (hg : ∀ x, key (g x) = key x) (k : String) :
    THas key (arr.modify i g) k ↔ THas key arr k := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨j, hj, rfl⟩ := mem_modify.mp hx
    split
    · exact ⟨_, Array.getElem_mem hj, (hg _).symm⟩
    · exact ⟨_, Array.getElem_mem hj, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hx
    refine ⟨(arr.modify i g)[j]'(by simpa using hj), Array.getElem_mem _, ?_⟩
    rw [Array.getElem_modify]; split <;> simp [hg]

/-- Setting the flag of entry `i`, at `k0`, adds that flag at `k0` and no other. -/
theorem tflag_modify {arr : Array α} {i : Nat} (hi : i < arr.size) (g : α → α) (hg : ∀ x, key (g x) = key x)
    (b : Bool) (hf : ∀ x, flag (g x) = (flag x || b)) (k : String) :
    TFlag key flag (arr.modify i g) k ↔ TFlag key flag arr k ∨ (key arr[i] = k ∧ b = true) := by
  constructor
  · rintro ⟨x, hx, rfl, hfx⟩
    obtain ⟨j, hj, rfl⟩ := mem_modify.mp hx
    split
    · rename_i hij; subst hij
      simp only [↓reduceIte] at hfx
      rw [hf] at hfx
      cases hfi : flag arr[i]
      · rw [hfi] at hfx; exact .inr ⟨(hg _).symm, by simpa using hfx⟩
      · exact .inl ⟨_, Array.getElem_mem hj, (hg _).symm, hfi⟩
    · exact .inl ⟨_, Array.getElem_mem hj, rfl, by simpa [*] using hfx⟩
  · rintro (⟨x, hx, rfl, hfx⟩ | ⟨hk, hb⟩)
    · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hx
      refine ⟨(arr.modify i g)[j]'(by simpa using hj), Array.getElem_mem _, ?_, ?_⟩ <;>
        rw [Array.getElem_modify] <;> split <;> simp [hg, hf, hfx]
    · refine ⟨(arr.modify i g)[i]'(by simpa using hi), Array.getElem_mem _, ?_, ?_⟩ <;>
        rw [Array.getElem_modify] <;> simp [hg, hf, hk, hb]

theorem thas_push (arr : Array α) (e : α) (k : String) : THas key (arr.push e) k ↔ THas key arr k ∨ key e = k := by
  simp only [THas, Array.mem_push]
  constructor
  · rintro ⟨x, hx | rfl, hk⟩
    · exact .inl ⟨x, hx, hk⟩
    · exact .inr hk
  · rintro (⟨x, hx, hk⟩ | hk)
    · exact ⟨x, .inl hx, hk⟩
    · exact ⟨e, .inr rfl, hk⟩

theorem tflag_push (arr : Array α) (e : α) (k : String) :
    TFlag key flag (arr.push e) k ↔ TFlag key flag arr k ∨ (key e = k ∧ flag e = true) := by
  simp only [TFlag, Array.mem_push]
  constructor
  · rintro ⟨x, hx | rfl, hk⟩
    · exact .inl ⟨x, hx, hk⟩
    · exact .inr hk
  · rintro (⟨x, hx, hk⟩ | hk)
    · exact ⟨x, .inl hx, hk⟩
    · exact ⟨e, .inr rfl, hk⟩

/-- Noting an entry at `k0` with flag `b` in a table: the table keeps its
invariant, has an entry at `k0`, and has the flag at `k0` if `b`. -/
theorem tnote {arr arr' : Array α} {m m' : Std.HashMap String Nat} (h : TInv key arr m) (k0 : String) (b : Bool)
    (hsome : ∀ i, m[k0]? = some i → ∃ g : α → α, (∀ x, key (g x) = key x) ∧ (∀ x, flag (g x) = (flag x || b)) ∧
      m' = m ∧ arr' = arr.modify i g)
    (hnone : m[k0]? = none → ∃ e, key e = k0 ∧ flag e = b ∧ m' = m.insert k0 arr.size ∧ arr' = arr.push e) :
    TInv key arr' m' ∧ (∀ k, THas key arr' k ↔ THas key arr k ∨ k0 = k) ∧
      (∀ k, TFlag key flag arr' k ↔ TFlag key flag arr k ∨ (k0 = k ∧ b = true)) := by
  rcases hm : m[k0]? with _ | i
  · obtain ⟨e, he, hf, rfl, rfl⟩ := hnone hm
    subst he
    refine ⟨tinv_push key h e (h.2.2 _ hm), fun k => ?_, fun k => ?_⟩
    · exact thas_push key arr e k
    · rw [tflag_push, hf]
  · obtain ⟨g, hg, hf, rfl, rfl⟩ := hsome i hm
    obtain ⟨hi, hki⟩ := h.2.1 k0 i hm
    refine ⟨tinv_modify key h i g hg, fun k => ?_, fun k => ?_⟩
    · rw [thas_modify key i g hg]
      constructor
      · exact .inl
      · rintro (h | rfl)
        · exact h
        · exact ⟨_, Array.getElem_mem hi, hki⟩
    · rw [tflag_modify key flag hi g hg b hf, hki]

/-- The records' tables of rules and of bare `else`s, each one entry per
location. -/
def Inv (r : Records) : Prop :=
  TInv (·.1) r.rules r.ruleAt ∧ TInv (·.1) r.elses r.elseAt

/-- A rule at `k` is offered somewhere, and chosen somewhere. -/
def Offered (r : Records) (k : String) : Prop := THas (·.1) r.rules k
def Chosen (r : Records) (k : String) : Prop := TFlag (·.1) (·.2.chosen) r.rules k
/-- A bare `else` at `k` is somewhere, and needed somewhere. -/
def HasElse (r : Records) (k : String) : Prop := THas (·.1) r.elses k
def Needed (r : Records) (k : String) : Prop := TFlag (·.1) (·.2.2.2) r.elses k

theorem noteUse_spec {r : Records} (h : TInv (·.1) r.rules r.ruleAt) (path : String) (u : Use) :
    TInv (·.1) (noteUse path r u).rules (noteUse path r u).ruleAt ∧
    (∀ k, Offered (noteUse path r u) k ↔ Offered r k ∨ u.loc = k) ∧
    (∀ k, Chosen (noteUse path r u) k ↔ Chosen r k ∨ (u.loc = k ∧ u.chosen = true)) := by
  refine tnote (α := String × RuleUse) (·.1) (·.2.chosen) (arr' := (noteUse path r u).rules)
    (m' := (noteUse path r u).ruleAt) h u.loc u.chosen ?_ ?_
  · intro i hi
    unfold noteUse; rw [hi]
    cases hc : u.chosen
    · refine ⟨id, fun _ => rfl, fun _ => by simp, rfl, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply Array.ext (by simp)
      intro j h1 h2; rw [Array.getElem_modify]; split <;> rfl
    · exact ⟨fun (l, x) => (l, { x with chosen := true }), fun _ => rfl, fun _ => by simp, rfl, rfl⟩
  · intro hi
    unfold noteUse; rw [hi]
    exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem noteElse_spec {r : Records} (h : TInv (·.1) r.elses r.elseAt) (path : String)
    (e : Option (String × Call × Bool)) :
    TInv (·.1) (r.noteElse path e).elses (r.noteElse path e).elseAt ∧
    (∀ k, HasElse (r.noteElse path e) k ↔ HasElse r k ∨ ∃ c b, e = some (k, c, b)) ∧
    (∀ k, Needed (r.noteElse path e) k ↔ Needed r k ∨ ∃ c, e = some (k, c, true)) := by
  rcases e with _ | ⟨loc, call, needed⟩
  · exact ⟨h, fun k => by simp [noteElse], fun k => by simp [noteElse]⟩
  · obtain ⟨h1, h2, h3⟩ := tnote (·.1) (·.2.2.2) (arr' := (r.noteElse path (some (loc, call, needed))).elses)
      (m' := (r.noteElse path (some (loc, call, needed))).elseAt) h loc needed
      (fun i hi => by
        dsimp only [noteElse]; rw [hi]
        exact ⟨fun (l, c, p, n) => (l, c, p, n || needed), fun _ => rfl, fun _ => rfl, rfl, rfl⟩)
      (fun hi => by
        dsimp only [noteElse]; rw [hi]
        exact ⟨_, rfl, rfl, rfl, rfl⟩)
    refine ⟨h1, fun k => ?_, fun k => ?_⟩
    · rw [HasElse, h2]; simp only [Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro (h | rfl)
        · exact .inl h
        · exact .inr ⟨call, needed, rfl, rfl, rfl⟩
      · rintro (h | ⟨_, _, rfl, -, -⟩)
        · exact .inl h
        · exact .inr rfl
    · rw [Needed, h3]; simp only [Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro (h | ⟨rfl, hb⟩)
        · exact .inl h
        · exact .inr ⟨call, rfl, rfl, hb⟩
      · rintro (h | ⟨_, rfl, -, hb⟩)
        · exact .inl h
        · exact .inr ⟨rfl, hb⟩

theorem notePartial_tables (r : Records) (path : String) (l : Option Left) :
    (r.notePartial path l).rules = r.rules ∧ (r.notePartial path l).ruleAt = r.ruleAt ∧
    (r.notePartial path l).elses = r.elses ∧ (r.notePartial path l).elseAt = r.elseAt := by
  unfold notePartial; split
  · split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem noteElse_rules (r : Records) (path : String) (e : Option (String × Call × Bool)) :
    (r.noteElse path e).rules = r.rules ∧ (r.noteElse path e).ruleAt = r.ruleAt := by
  unfold noteElse; split
  · split <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem noteUse_elses (r : Records) (path : String) (u : Use) :
    (noteUse path r u).elses = r.elses ∧ (noteUse path r u).elseAt = r.elseAt := by
  unfold noteUse; split
  · split <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- Noting a position's checks: the tables keep one entry per location; a rule
is offered, or chosen, where it was or where the position's uses say; a bare
`else` is there, or needed, where it was or where the position's says. -/
theorem note_spec {r : Records} (h : Inv r) (c : Checked) (path : String) :
    Inv (r.note c path) ∧
    (∀ k, Offered (r.note c path) k ↔ Offered r k ∨ ∃ u ∈ c.uses, u.loc = k) ∧
    (∀ k, Chosen (r.note c path) k ↔ Chosen r k ∨ ∃ u ∈ c.uses, u.loc = k ∧ u.chosen = true) ∧
    (∀ k, HasElse (r.note c path) k ↔ HasElse r k ∨ ∃ call b, c.bareElse = some (k, call, b)) ∧
    (∀ k, Needed (r.note c path) k ↔ Needed r k ∨ ∃ call, c.bareElse = some (k, call, true)) := by
  unfold note
  rw [← Array.foldl_toList]
  obtain ⟨p1, p2, p3, p4⟩ := notePartial_tables r path c.left
  generalize r.notePartial path c.left = r1 at p1 p2 p3 p4
  obtain ⟨e1, e2⟩ := noteElse_rules r1 path c.bareElse
  have he := noteElse_spec (r := r1) (by rw [p3, p4]; exact h.2) path c.bareElse
  generalize r1.noteElse path c.bareElse = r2 at e1 e2 he
  obtain ⟨he1, he2, he3⟩ := he
  -- the uses, one at a time
  have key : ∀ (l : List Use) (r : Records), TInv (·.1) r.rules r.ruleAt →
      TInv (·.1) (l.foldl (noteUse path) r).rules (l.foldl (noteUse path) r).ruleAt ∧
      (l.foldl (noteUse path) r).elses = r.elses ∧ (l.foldl (noteUse path) r).elseAt = r.elseAt ∧
      (∀ k, Offered (l.foldl (noteUse path) r) k ↔ Offered r k ∨ ∃ u ∈ l, u.loc = k) ∧
      (∀ k, Chosen (l.foldl (noteUse path) r) k ↔ Chosen r k ∨ ∃ u ∈ l, u.loc = k ∧ u.chosen = true) := by
    intro l
    induction l with
    | nil => intro r h; exact ⟨h, rfl, rfl, fun k => by simp, fun k => by simp⟩
    | cons u l ih =>
      intro r h
      obtain ⟨n1, n2, n3⟩ := noteUse_spec h path u
      obtain ⟨u1, u2⟩ := noteUse_elses r path u
      obtain ⟨i1, i2, i3, i4, i5⟩ := ih _ n1
      rw [List.foldl_cons]
      refine ⟨i1, i2.trans u1, i3.trans u2, fun k => ?_, fun k => ?_⟩
      · rw [i4, n2]; simp only [List.mem_cons, exists_eq_or_imp, or_assoc]
      · rw [i5, n3]; simp only [List.mem_cons, exists_eq_or_imp, or_assoc]
  obtain ⟨k1, k2, k3, k4, k5⟩ := key c.uses.toList r2 (by rw [e1, e2, p1, p2]; exact h.1)
  have hr2 : ∀ k, Offered r2 k ↔ Offered r k := fun k => by simp only [Offered, e1, p1]
  have hc2 : ∀ k, Chosen r2 k ↔ Chosen r k := fun k => by simp only [Chosen, e1, p1]
  have hh1 : ∀ k, HasElse r1 k ↔ HasElse r k := fun k => by simp only [HasElse, p3]
  have hn1 : ∀ k, Needed r1 k ↔ Needed r k := fun k => by simp only [Needed, p3]
  refine ⟨⟨k1, by rw [k2, k3]; exact he1⟩, fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
  · rw [k4, hr2]; simp [Array.mem_toList_iff]
  · rw [k5, hc2]; simp [Array.mem_toList_iff]
  · have : HasElse (List.foldl (noteUse path) r2 c.uses.toList) k ↔ HasElse r2 k := by simp only [HasElse, k2]
    rw [this, he2, hh1]
  · have : Needed (List.foldl (noteUse path) r2 c.uses.toList) k ↔ Needed r2 k := by simp only [Needed, k2]
    rw [this, he3, hn1]

theorem inj_of_nodup_map {β : Type} (f : α → β) : ∀ {l : List α}, (l.map f).Nodup →
    ∀ {x y : α}, x ∈ l → y ∈ l → f x = f y → x = y
  | [], _, _, _, hx, _, _ => by cases hx
  | a :: l, h, x, y, hx, hy, hf => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hx with ex | lx
    · rcases List.mem_cons.mp hy with ey | ly
      · rw [ex, ey]
      · rw [ex] at hf; exact absurd (hf ▸ List.mem_map_of_mem ly) h.1
    · rcases List.mem_cons.mp hy with ey | ly
      · rw [ey] at hf; exact absurd (hf.symm ▸ List.mem_map_of_mem lx) h.1
      · exact inj_of_nodup_map f h.2 lx ly hf

theorem eq_of_key {arr : Array α} {m : Std.HashMap String Nat} (h : TInv key arr m) {x y : α} (hx : x ∈ arr)
    (hy : y ∈ arr) (hk : key x = key y) : x = y :=
  inj_of_nodup_map key h.1 (Array.mem_toList_iff.mpr hx) (Array.mem_toList_iff.mpr hy) hk

/-- A rule is reported never chosen exactly when it is offered somewhere and
chosen nowhere. -/
theorem neverChosen_iff {r : Records} (h : Inv r) (k : String) :
    (∃ u, (k, u) ∈ r.neverChosen) ↔ Offered r k ∧ ¬ Chosen r k := by
  simp only [neverChosen, List.mem_filter, Array.mem_toList_iff, Bool.not_eq_true']
  constructor
  · rintro ⟨u, hu, hc⟩
    refine ⟨⟨_, hu, rfl⟩, fun ⟨x, hx, hxk, hxc⟩ => ?_⟩
    have := eq_of_key (·.1) h.1 hx hu hxk
    subst this; simp_all
  · rintro ⟨⟨x, hx, rfl⟩, hn⟩
    refine ⟨x.2, hx, ?_⟩
    cases hc : x.2.chosen
    · rfl
    · exact absurd ⟨x, hx, rfl, hc⟩ hn

/-- A bare `else` is reported never needed exactly when some position has it
and none needs it. -/
theorem neverNeeded_iff {r : Records} (h : Inv r) (k : String) :
    (∃ c p, (k, c, p) ∈ r.neverNeeded) ↔ HasElse r k ∧ ¬ Needed r k := by
  simp only [neverNeeded, List.mem_map, List.mem_filter, Array.mem_toList_iff, Bool.not_eq_true', Prod.mk.injEq]
  constructor
  · rintro ⟨c, p, ⟨l, c', p', n⟩, ⟨hx, hn⟩, rfl, rfl, rfl⟩
    refine ⟨⟨_, hx, rfl⟩, fun ⟨y, hy, hyk, hyn⟩ => ?_⟩
    have := eq_of_key (·.1) h.2 hy hx hyk
    subst this; simp_all
  · rintro ⟨⟨⟨l, c, p, n⟩, hx, rfl⟩, hn⟩
    refine ⟨c, p, ⟨l, c, p, n⟩, ⟨hx, ?_⟩, rfl, rfl, rfl⟩
    cases n
    · rfl
    · exact absurd ⟨_, hx, rfl, rfl⟩ hn

end Tables

end Records

variable (f : Pos → Id Expansion)

theorem walkFrom_run (fuel : Nat) (p : Pos) (path : String) (st : Walk) :
    (walkFrom f (fuel + 1) p path).run st =
      match st.done[p.slot]? with
      | some ids => (ids, st.revisit p path ids)
      | none =>
        let ex := (f p).run
        let st1 := ({ st with done := st.done.insert p.slot #[] }).note ex.checked path
        let r := (nodesFrom f fuel p.slot.1 path ex.calls #[]).run st1
        (r.1, r.2.finish p path r.1 ex.dealt) := by
  rw [walkFrom]
  simp only [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, modify, modifyGet,
    MonadStateOf.modifyGet]
  rcases st.done[p.slot]? with _ | ids <;> rfl

theorem walkFrom_zero (p : Pos) (path : String) (st : Walk) : (walkFrom f 0 p path).run st = (#[], st) := by
  rw [walkFrom]; rfl

theorem nodesFrom_nil (fuel : Nat) (k : Key) (path : String) (ids : Array Nat) (st : Walk) :
    (nodesFrom f fuel k path [] ids).run st = (ids, st) := by
  rw [nodesFrom]; rfl

/-- What the walk does after a call: goes on to the position after it, or
stops. -/
def stepTo (fuel : Nat) (nx : Next) (after : String) (st : Walk) : Array Nat × Walk :=
  match nx with
  | .pos q => (walkFrom f fuel q after).run st
  | .capped => (#[], st.cap after)
  | .ends => (#[], st)

theorem nodesFrom_cons (fuel : Nat) (k : Key) (path : String) (it : Item) (nx : Next) (tie : List Diagnostic)
    (rest : List (Item × Next × List Diagnostic)) (ids : Array Nat) (st : Walk) :
    (nodesFrom f fuel k path ((it, nx, tie) :: rest) ids).run st =
      let node : Node := { call := it.offer.call, rule := it.offer.rule, needs := it.offer.needs,
                           catchAll := it.catchAll, priority := it.priority, system := k.side == .northSouth }
      let (i, st1) := st.addNode k node
      let after := extend path it.offer.call
      let st2 := tie.foldl (fun st t => st.report { t with path := after }) st1
      let (children, st3) := stepTo f fuel nx after st2
      (nodesFrom f fuel k path rest (ids.push i)).run (st3.setChildren i children) := by
  rw [nodesFrom]
  simp only [StateT.run, bind, StateT.bind, pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
  cases nx <;> rfl

/-- What a diagnostic is reported once by. -/
def dkey (d : Diagnostic) : String × String × String := (d.level.name, d.message, d.loc)

/-- `st'` keeps every slot and report of `st`. -/
def Grows (st st' : Walk) : Prop :=
  (∀ x, st.done.contains x = true → st'.done.contains x = true) ∧
  (∀ k, st.reported.contains k = true → st'.reported.contains k = true)

theorem Grows.refl (st : Walk) : Grows st st := ⟨fun _ h => h, fun _ h => h⟩
theorem Grows.trans {a b c : Walk} (h1 : Grows a b) (h2 : Grows b c) : Grows a c :=
  ⟨fun x h => h2.1 x (h1.1 x h), fun k h => h2.2 k (h1.2 k h)⟩

theorem report_done (st : Walk) (d : Diagnostic) : (st.report d).done = st.done := by
  unfold Walk.report; dsimp only; split <;> rfl

theorem report_grows (st : Walk) (d : Diagnostic) : Grows st (st.report d) := by
  refine ⟨fun x h => by rw [report_done]; exact h, fun k h => ?_⟩
  unfold Walk.report; dsimp only; split
  · exact h
  · simp only [Std.HashSet.contains_insert]; simp [h]

theorem report_has (st : Walk) (d : Diagnostic) : (st.report d).reported.contains (dkey d) = true := by
  unfold Walk.report; dsimp only; split
  · rename_i h; exact h
  · simp [dkey]

theorem foldl_report_grows {α : Type} (l : List α) (g : α → Diagnostic) (st : Walk) :
    Grows st (l.foldl (fun st t => st.report (g t)) st) := by
  induction l generalizing st with
  | nil => exact Grows.refl st
  | cons a l ih => exact (report_grows st (g a)).trans (ih _)

theorem foldl_report_has {α : Type} (l : List α) (g : α → Diagnostic) (st : Walk) :
    ∀ a ∈ l, (l.foldl (fun st t => st.report (g t)) st).reported.contains (dkey (g a)) = true := by
  induction l generalizing st with
  | nil => intro a h; cases h
  | cons b l ih =>
    intro a h
    rcases List.mem_cons.mp h with rfl | h
    · exact (foldl_report_grows l g _).2 _ (report_has st (g a))
    · exact ih _ a h

theorem note_grows (st : Walk) (c : Checked) (path : String) : Grows st (st.note c path) := by
  unfold Walk.note
  have := foldl_report_grows c.diagnostics.toList (fun d => { d with path }) st
  rw [Array.foldl_toList] at this
  exact ⟨this.1, this.2⟩

theorem note_has (st : Walk) (c : Checked) (path : String) :
    ∀ d ∈ c.diagnostics, (st.note c path).reported.contains (dkey d) = true := by
  intro d hd
  unfold Walk.note
  have := foldl_report_has c.diagnostics.toList (fun d => { d with path }) st d (Array.mem_toList_iff.mpr hd)
  rw [Array.foldl_toList] at this
  exact this

theorem addNode_grows (st : Walk) (k : Key) (node : Node) : Grows st (st.addNode k node).2 := by
  unfold Walk.addNode; split <;> exact Grows.refl _

theorem setChildren_grows (st : Walk) (i : Nat) (c : Array Nat) : Grows st (st.setChildren i c) := Grows.refl _
theorem cap_grows (st : Walk) (a : String) : Grows st (st.cap a) := Grows.refl _

theorem gap_grows (st : Walk) (p : Pos) (path : String) (dealt : Unit → Bool) : Grows st (st.gap p path dealt) := by
  unfold Walk.gap; split
  · exact Grows.refl _
  · split <;> exact Grows.refl _

theorem revisit_grows (st : Walk) (p : Pos) (path : String) (ids : Array Nat) : Grows st (st.revisit p path ids) := by
  unfold Walk.revisit; dsimp only; split
  · refine Grows.trans ?_ (gap_grows _ _ _ _); exact ⟨fun _ h => h, fun _ h => h⟩
  · exact ⟨fun _ h => h, fun _ h => h⟩

theorem finish_grows (st : Walk) (p : Pos) (path : String) (ids : Array Nat) (dealt : Bool) :
    Grows st (st.finish p path ids dealt) ∧ (st.finish p path ids dealt).done.contains p.slot = true := by
  have hi : Grows st { st with done := st.done.insert p.slot ids } :=
    ⟨fun x h => by simp [Std.HashMap.contains_insert, h], fun k h => h⟩
  have hc : ({ st with done := st.done.insert p.slot ids } : Walk).done.contains p.slot = true := by simp
  unfold Walk.finish; dsimp only; split
  · exact ⟨hi.trans (gap_grows _ _ _ _), (gap_grows _ _ _ _).1 _ hc⟩
  · exact ⟨hi, hc⟩

section Spec
variable (sys : System)

/-- A position as the walk makes them: reached, in the system's situations,
in the slot of its key and situations. -/
def Proper (p : Pos) : Prop :=
  State.Reach p.state ∧ p.tiers = sys.tiers p.state ∧ p.slot = (key p.state, situationKey p.tiers)

/-- `q` is where the walk goes after some call at `r`. -/
def Succ (r q : Pos) : Prop :=
  ∃ it ∈ (expansion r.state r.tiers).items,
    Next.ofPure sys (Dispatch.of sys.situations) ((expansion r.state r.tiers).next r.state it) = .pos q

/-- Slot `x` is worked out in `st`: some position in it has its checks
reported, and the slots after it are in `st`. -/
def Good (st : Walk) (x : Slot) : Prop :=
  ∃ r, Proper sys r ∧ r.slot = x ∧ (∀ q, Succ sys r q → st.done.contains q.slot = true) ∧
    ∀ dg ∈ (expansion r.state r.tiers).checked.diagnostics, st.reported.contains (dkey dg) = true

/-- Every slot `st'` has that `st` had not is worked out. -/
def NewGood (st st' : Walk) : Prop :=
  ∀ x, st'.done.contains x = true → st.done.contains x = false → Good sys st' x

theorem Good.grow {st st' : Walk} {x : Slot} (h : Good sys st x) (hg : Grows st st') : Good sys st' x := by
  obtain ⟨r, hr, hx, hs, hd⟩ := h
  exact ⟨r, hr, hx, fun q hq => hg.1 _ (hs q hq), fun dg hdg => hg.2 _ (hd dg hdg)⟩

theorem NewGood.refl (st : Walk) : NewGood sys st st := fun x h h' => by rw [h] at h'; cases h'

theorem NewGood.trans {a b c : Walk} (h1 : NewGood sys a b) (h2 : NewGood sys b c) (hg : Grows b c) :
    NewGood sys a c := by
  intro x hc ha
  cases hb : b.done.contains x
  · exact h2 x hc hb
  · exact (h1 x hb ha).grow sys hg

theorem NewGood.of_done {a b : Walk} (hd : ∀ x, b.done.contains x = true → a.done.contains x = true) :
    NewGood sys a b := by
  intro x hb ha; rw [hd x hb] at ha; cases ha

/-- The records' tables of rules and of bare `else`s. -/
def Walk.tables (st : Walk) : Array (String × RuleUse) × Std.HashMap String Nat ×
    Array (String × Call × String × Bool) × Std.HashMap String Nat :=
  (st.records.rules, st.records.ruleAt, st.records.elses, st.records.elseAt)

/-- `st'` keeps all of `st`, works out no new slot, and notes no checks. -/
def Tame (st st' : Walk) : Prop := Grows st st' ∧ st'.done = st.done ∧ st'.tables = st.tables

theorem Tame.refl (st : Walk) : Tame st st := ⟨Grows.refl st, rfl, rfl⟩
theorem Tame.trans {a b c : Walk} (h1 : Tame a b) (h2 : Tame b c) : Tame a c :=
  ⟨h1.1.trans h2.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩
theorem Tame.newGood {a b : Walk} (h : Tame a b) : NewGood sys a b :=
  NewGood.of_done sys fun x hx => by rw [h.2.1] at hx; exact hx

theorem report_records (st : Walk) (d : Diagnostic) : (st.report d).records = st.records := by
  unfold Walk.report; dsimp only; split <;> rfl

theorem report_tame (st : Walk) (d : Diagnostic) : Tame st (st.report d) :=
  ⟨report_grows st d, report_done st d, by simp only [Walk.tables, report_records]⟩

theorem foldl_report_tame {α : Type} (l : List α) (g : α → Diagnostic) (st : Walk) :
    Tame st (l.foldl (fun st t => st.report (g t)) st) := by
  induction l generalizing st with
  | nil => exact Tame.refl st
  | cons a l ih => exact (report_tame st (g a)).trans (ih _)

theorem note_tame (st : Walk) (c : Checked) (path : String) : Grows st (st.note c path) ∧ (st.note c path).done = st.done := by
  unfold Walk.note
  have := foldl_report_tame c.diagnostics.toList (fun d => { d with path }) st
  rw [Array.foldl_toList] at this
  exact ⟨this.1, this.2.1⟩

theorem addNode_tame (st : Walk) (k : Key) (node : Node) : Tame st (st.addNode k node).2 := by
  unfold Walk.addNode; split <;> exact ⟨Grows.refl _, rfl, rfl⟩

theorem setChildren_tame (st : Walk) (i : Nat) (c : Array Nat) : Tame st (st.setChildren i c) :=
  ⟨Grows.refl _, rfl, rfl⟩
theorem cap_tame (st : Walk) (a : String) : Tame st (st.cap a) := ⟨Grows.refl _, rfl, rfl⟩

theorem gap_tame (st : Walk) (p : Pos) (path : String) (dealt : Unit → Bool) : Tame st (st.gap p path dealt) := by
  unfold Walk.gap; split
  · exact Tame.refl _
  · dsimp only; split <;> exact ⟨Grows.refl _, rfl, rfl⟩

theorem revisit_tame (st : Walk) (p : Pos) (path : String) (ids : Array Nat) : Tame st (st.revisit p path ids) := by
  unfold Walk.revisit; dsimp only; split
  · refine Tame.trans ?_ (gap_tame _ _ _ _); exact ⟨⟨fun _ h => h, fun _ h => h⟩, rfl, rfl⟩
  · exact ⟨⟨fun _ h => h, fun _ h => h⟩, rfl, rfl⟩

theorem finish_done (st : Walk) (p : Pos) (path : String) (ids : Array Nat) (dealt : Bool) :
    (st.finish p path ids dealt).done = st.done.insert p.slot ids := by
  unfold Walk.finish; dsimp only; split
  · exact (gap_tame _ _ _ _).2.1
  · rfl

theorem calls_expandAt (r : Pos) :
    (expandAt sys (Dispatch.of sys.situations) r).calls =
      (expansion r.state r.tiers).items.toList.map fun it =>
        (it, Next.ofPure sys (Dispatch.of sys.situations) ((expansion r.state r.tiers).next r.state it),
          tieAt (Dispatch.of sys.situations) ((expansion r.state r.tiers).next r.state it)) := by
  simp only [Expansion.calls, expandAt, Array.toList_map, List.map_map]
  generalize (expansion r.state r.tiers).items.toList = l
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.zip_cons_cons, ih, Function.comp]

/-- Where the walk goes after a call at a position as it makes them is again
such a position, one call deeper. -/
theorem proper_ofPure {r : Pos} (hr : Proper sys r) {it : Item} (hit : it ∈ (expansion r.state r.tiers).items)
    {q : Pos} (hq : Next.ofPure sys (Dispatch.of sys.situations) ((expansion r.state r.tiers).next r.state it) = .pos q) :
    Proper sys q ∧ q.state.depth = r.state.depth + 1 ∧ q.state.depth < sys.maxDepth := by
  unfold Next.ofPure at hq
  split at hq
  · cases hq
  · split at hq
    · cases hq
    · rename_i h2
      simp only [Next.pos.injEq] at hq
      subst hq
      obtain ⟨e, he⟩ := next_step (expansion r.state r.tiers) r.state it
      refine ⟨⟨reach_next hr.1 _ hit, System.tiersIn_eq sys _, rfl⟩, ?_, by dsimp only; omega⟩
      simp only [he, State.depth_step]

/-- Alike positions go on alike: where the walk goes after one, it goes
after the other to a position of the same slot. -/
theorem ofPure_agree (hn : sys.noNames = true) {s s' : State} (ha : State.Agree s s') {q : Pos}
    (hq : Next.ofPure sys (Dispatch.of sys.situations) s = .pos q) :
    ∃ q', Next.ofPure sys (Dispatch.of sys.situations) s' = .pos q' ∧ q'.slot = q.slot := by
  have e1 : s.finished = s'.finished := by
    have := congrArg State.finished ha.1; exact this
  have e2 : s.standing = s'.standing := by
    have := congrArg State.standing ha.1; exact this
  have e3 : s.depth = s'.depth := by
    have := congrArg State.depth ha.1; exact this
  unfold Next.ofPure at hq ⊢
  rw [← e1, ← e2, ← e3]
  split at hq
  · cases hq
  · rename_i h1
    split at hq
    · cases hq
    · rename_i h2
      simp only [Next.pos.injEq] at hq
      subst hq
      simp only [h1, h2, ↓reduceIte]
      refine ⟨_, rfl, ?_⟩
      simp only [System.tiersIn_eq, tiers_agree hn ha, key_of_agree ha]

/-- Two positions of one slot go on alike: where the walk goes after a call
at one, it goes after that call at the other to a position of the same slot. -/
theorem succ_share (hn : sys.noNames = true) {q r q' : Pos} (hq : Proper sys q) (hr : Proper sys r)
    (hs : r.slot = q.slot) (h : Succ sys q q') : ∃ q'', Succ sys r q'' ∧ q''.slot = q'.slot := by
  obtain ⟨it, hit, hq'⟩ := h
  have hk : key q.state = key r.state := by
    have := congrArg Prod.fst hs; rw [hr.2.2, hq.2.2] at this; exact this.symm
  obtain ⟨ht, hex, -⟩ := share hn hq.1 hr.1 hk
  have hE : expansion r.state r.tiers = expansion q.state q.tiers := by
    rw [hr.2.1, hq.2.1, ht, hex]
  have ha := agree_of_key hq.1.inv hr.1.inv hk
  have hna := next_agree hq.1.inv hr.1.inv ha (expansion q.state q.tiers) it
  obtain ⟨q'', h1, h2⟩ := ofPure_agree sys hn hna hq'
  exact ⟨q'', ⟨it, by rw [hE]; exact hit, by rw [hE]; exact h1⟩, h2⟩

/-- The root position. -/
def rootPos : Pos :=
  let s := State.start .north
  let ts := sys.tiersIn (Dispatch.of sys.situations) s
  ⟨s, ts, (key s, situationKey ts)⟩

/-- The positions the walk goes to from the root, call by call. -/
inductive Walked : Pos → Prop
  | root {q} : Succ sys (rootPos sys) q → Walked q
  | step {q q'} : Walked q → Succ sys q q' → Walked q'

theorem proper_root : Proper sys (rootPos sys) :=
  ⟨State.Reach.start, System.tiersIn_eq sys _, rfl⟩

theorem Succ.proper {r q : Pos} (hr : Proper sys r) (h : Succ sys r q) : Proper sys q := by
  obtain ⟨it, hit, hq⟩ := h; exact (proper_ofPure sys hr hit hq).1

theorem Walked.proper {q : Pos} (h : Walked sys q) : Proper sys q := by
  induction h with
  | root h => exact h.proper sys (proper_root sys)
  | step _ h ih => exact h.proper sys ih

theorem expansion_of_slot (hn : sys.noNames = true) {q r : Pos} (hq : Proper sys q) (hr : Proper sys r)
    (hs : r.slot = q.slot) : expansion r.state r.tiers = expansion q.state q.tiers := by
  have hk : key q.state = key r.state := by
    have := congrArg Prod.fst hs; rw [hr.2.2, hq.2.2] at this; exact this.symm
  obtain ⟨ht, hex, -⟩ := share hn hq.1 hr.1 hk
  rw [hr.2.1, hq.2.1, ht, hex]

theorem contains_insert_iff {β : Type} (m : Std.HashMap Slot β) (k x : Slot) (v : β) :
    (m.insert k v).contains x = true ↔ k = x ∨ m.contains x = true := by
  simp [Std.HashMap.contains_insert]

/-- Slot `x` is the root's, or that of a position the walk goes to. -/
def WR (x : Slot) : Prop := x = (rootPos sys).slot ∨ ∃ q, Walked sys q ∧ q.slot = x

/-- The checks of slot `x` are noted in `st`: it is worked out, or in `B`
(the root's, once the walk starts). -/
def Noted (B : Slot → Prop) (st : Walk) (x : Slot) : Prop := st.done.contains x = true ∨ B x

/-- The checks of a position in slot `x` have `P`. -/
def CheckAt (x : Slot) (P : Checked → Prop) : Prop :=
  ∃ r, Proper sys r ∧ r.slot = x ∧ P (expansion r.state r.tiers).checked

theorem checkAt_iff (hn : sys.noNames = true) {r : Pos} (hr : Proper sys r) (P : Checked → Prop) :
    CheckAt sys r.slot P ↔ P (expansion r.state r.tiers).checked := by
  constructor
  · rintro ⟨r', hr', hs, hP⟩
    rwa [expansion_of_slot sys hn hr hr' hs] at hP
  · exact fun h => ⟨r, hr, rfl, h⟩

/-- Which rules are offered somewhere, `k` its location. -/
def UsedP (k : String) (c : Checked) : Prop := ∃ u ∈ c.uses, u.loc = k
/-- Which rules are chosen somewhere. -/
def ChosenP (k : String) (c : Checked) : Prop := ∃ u ∈ c.uses, u.loc = k ∧ u.chosen = true
/-- Which bare `else`s are somewhere. -/
def ElseP (k : String) (c : Checked) : Prop := ∃ call b, c.bareElse = some (k, call, b)
/-- Which bare `else`s are needed somewhere. -/
def NeededP (k : String) (c : Checked) : Prop := ∃ call, c.bareElse = some (k, call, true)

/-- The records of `st` are those of the checks it noted, every slot it
worked out the root's or one the walk goes to. -/
def RecOk (B : Slot → Prop) (st : Walk) : Prop :=
  Records.Inv st.records ∧ (∀ x, st.done.contains x = true → WR sys x) ∧ ∀ k,
    (Records.Offered st.records k ↔ ∃ x, Noted B st x ∧ CheckAt sys x (UsedP k)) ∧
    (Records.Chosen st.records k ↔ ∃ x, Noted B st x ∧ CheckAt sys x (ChosenP k)) ∧
    (Records.HasElse st.records k ↔ ∃ x, Noted B st x ∧ CheckAt sys x (ElseP k)) ∧
    (Records.Needed st.records k ↔ ∃ x, Noted B st x ∧ CheckAt sys x (NeededP k))

theorem Tame.recOk {B : Slot → Prop} {st st' : Walk} (h : Tame st st') (hr : RecOk sys B st) : RecOk sys B st' := by
  obtain ⟨-, hd, ht⟩ := h
  simp only [Walk.tables, Prod.mk.injEq] at ht
  obtain ⟨t1, t2, t3, t4⟩ := ht
  simp only [RecOk, Noted, Records.Inv, Records.Offered, Records.Chosen, Records.HasElse, Records.Needed,
    hd, t1, t2, t3, t4] at hr ⊢
  exact hr

/-- Noting a position's checks where the noted slots grow by its slot. -/
theorem noted_step (hn : sys.noNames = true) {B B' : Slot → Prop} {st st' : Walk} {r : Pos} (hr : Proper sys r)
    (hx : ∀ x, Noted B' st' x ↔ Noted B st x ∨ x = r.slot) (P : Checked → Prop) :
    (∃ x, Noted B' st' x ∧ CheckAt sys x P) ↔ (∃ x, Noted B st x ∧ CheckAt sys x P) ∨
      P (expansion r.state r.tiers).checked := by
  simp only [hx]
  constructor
  · rintro ⟨x, hx | rfl, hc⟩
    · exact .inl ⟨x, hx, hc⟩
    · exact .inr ((checkAt_iff sys hn hr P).mp hc)
  · rintro (⟨x, hx, hc⟩ | hP)
    · exact ⟨x, .inl hx, hc⟩
    · exact ⟨r.slot, .inr rfl, (checkAt_iff sys hn hr P).mpr hP⟩

/-- Noting the checks of `r` in a walk whose records are those of what it
noted, its noted slots grown by `r`'s. -/
theorem recOk_note (hn : sys.noNames = true) {B B' : Slot → Prop} {st : Walk} (h : RecOk sys B st) {r : Pos}
    (hr : Proper sys r)
    (done : Std.HashMap Slot (Array Nat)) (hwr : ∀ x, done.contains x = true → st.done.contains x = true ∨ x = r.slot)
    (hwr' : WR sys r.slot)
    (hx : ∀ x, (done.contains x = true ∨ B' x) ↔ Noted B st x ∨ x = r.slot) (path : String) :
    RecOk sys B' (({ st with done } : Walk).note (expansion r.state r.tiers).checked path) := by
  obtain ⟨hi, hw, hk⟩ := h
  unfold Walk.note
  have t := foldl_report_tame (expansion r.state r.tiers).checked.diagnostics.toList (fun d => { d with path })
    ({ st with done } : Walk)
  rw [Array.foldl_toList] at t
  generalize (expansion r.state r.tiers).checked.diagnostics.foldl _ ({ st with done } : Walk) = w at t ⊢
  obtain ⟨-, td, tt⟩ := t
  simp only [Walk.tables, Prod.mk.injEq] at tt
  obtain ⟨t1, t2, t3, t4⟩ := tt
  have hi' : Records.Inv w.records := by
    simp only [Records.Inv, t1, t2, t3, t4]; exact hi
  obtain ⟨n0, n1, n2, n3, n4⟩ := Records.note_spec hi' (expansion r.state r.tiers).checked path
  have hN : ∀ x, Noted B' ({ w with records := w.records.note (expansion r.state r.tiers).checked path } : Walk) x ↔
      Noted B st x ∨ x = r.slot := fun x => by simp only [Noted, td]; exact hx x
  have eO : ∀ k, Records.Offered w.records k ↔ Records.Offered st.records k := fun k => by
    simp only [Records.Offered, t1]
  have eC : ∀ k, Records.Chosen w.records k ↔ Records.Chosen st.records k := fun k => by
    simp only [Records.Chosen, t1]
  have eH : ∀ k, Records.HasElse w.records k ↔ Records.HasElse st.records k := fun k => by
    simp only [Records.HasElse, t3]
  have eN : ∀ k, Records.Needed w.records k ↔ Records.Needed st.records k := fun k => by
    simp only [Records.Needed, t3]
  refine ⟨n0, fun x hc => ?_, fun k => ⟨?_, ?_, ?_, ?_⟩⟩
  · simp only [td] at hc
    rcases hwr x hc with hc | rfl
    · exact hw x hc
    · exact hwr'
  · rw [n1, eO, (hk k).1, noted_step sys hn hr hN]; rfl
  · rw [n2, eC, (hk k).2.1, noted_step sys hn hr hN]; rfl
  · rw [n3, eH, (hk k).2.2.1, noted_step sys hn hr hN]; rfl
  · rw [n4, eN, (hk k).2.2.2, noted_step sys hn hr hN]; rfl

theorem recOk_done {B : Slot → Prop} {st : Walk} (h : RecOk sys B st) (done : Std.HashMap Slot (Array Nat))
    (hd : ∀ x, done.contains x = true ↔ st.done.contains x = true) : RecOk sys B ({ st with done } : Walk) := by
  obtain ⟨hi, hw, hk⟩ := h
  have hN : ∀ x, Noted B ({ st with done } : Walk) x ↔ Noted B st x := fun x => by simp only [Noted, hd]
  refine ⟨hi, fun x hx => hw x ((hd x).mp hx), fun k => ?_⟩
  simp only [hN]; exact hk k

theorem recOk_finish {B : Slot → Prop} {st : Walk} (h : RecOk sys B st) {p : Pos} (hp : st.done.contains p.slot = true)
    (path : String) (ids : Array Nat) (dealt : Bool) : RecOk sys B (st.finish p path ids dealt) := by
  have h1 := recOk_done sys h (st.done.insert p.slot ids) fun x => by
    rw [contains_insert_iff]
    constructor
    · rintro (rfl | hx)
      · exact hp
      · exact hx
    · exact .inr
  unfold Walk.finish; dsimp only; split
  · exact (gap_tame _ _ _ _).recOk sys h1
  · exact h1

/-- The root's slot. -/
def RootB (x : Slot) : Prop := x = (rootPos sys).slot

/-- The slot after a call at a position of a slot the walk goes to is one the
walk goes to. -/
theorem wr_succ (hn : sys.noNames = true) {r q : Pos} (hr : Proper sys r) (hwr : WR sys r.slot) (h : Succ sys r q) :
    WR sys q.slot := by
  rcases hwr with hwr | ⟨p, hp, hps⟩
  · obtain ⟨q', h1, h2⟩ := succ_share sys hn hr (proper_root sys) hwr.symm h
    exact .inr ⟨q', .root h1, h2⟩
  · obtain ⟨q', h1, h2⟩ := succ_share sys hn hr (hp.proper sys) hps h
    exact .inr ⟨q', .step hp h1, h2⟩

/-- What `walkFrom f fuel` does to a position as the walk makes them, deep
enough for `fuel`: keeps all it had, works out its slot, and works out every
slot it adds. -/
def WalkOk (fuel : Nat) : Prop :=
  ∀ (p : Pos) (path : String) (st : Walk), Proper sys p → p.state.depth < sys.maxDepth →
    sys.maxDepth < p.state.depth + fuel → WR sys p.slot → RecOk sys (RootB sys) st →
    let st' := ((walkFrom f fuel p path).run st).2
    Grows st st' ∧ st'.done.contains p.slot = true ∧ NewGood sys st st' ∧ RecOk sys (RootB sys) st'

/-- What `nodesFrom f fuel` does with calls at `r`: keeps all it had, works
out every slot it adds, and works out the slot after each call. -/
theorem nodes_ok (hn : sys.noNames = true) {fuel : Nat} (hw : WalkOk f sys fuel) {r : Pos} (hr : Proper sys r)
    (hwr : WR sys r.slot) (hd : sys.maxDepth < r.state.depth + 1 + fuel) (k : Key) (path : String) :
    ∀ (calls : List (Item × Next × List Diagnostic)) (ids : Array Nat) (st : Walk),
    (∀ c ∈ calls, c ∈ (expandAt sys (Dispatch.of sys.situations) r).calls) → RecOk sys (RootB sys) st →
    let st' := ((nodesFrom f fuel k path calls ids).run st).2
    Grows st st' ∧ NewGood sys st st' ∧ (∀ c ∈ calls, ∀ q, c.2.1 = .pos q → st'.done.contains q.slot = true) ∧
      RecOk sys (RootB sys) st' := by
  intro calls
  induction calls with
  | nil =>
    intro ids st _ hrec; rw [nodesFrom_nil]; exact ⟨Grows.refl _, NewGood.refl sys _, (fun _ h => by cases h), hrec⟩
  | cons c rest ih =>
    intro ids st hsub hrec
    obtain ⟨it, nx, tie⟩ := c
    have hc := hsub _ (List.mem_cons_self ..)
    rw [calls_expandAt] at hc
    obtain ⟨it', hit, hc⟩ := List.mem_map.mp hc
    replace hit := Array.mem_toList_iff.mp hit
    simp only [Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl, rfl⟩ := hc
    rw [nodesFrom_cons]
    dsimp only
    generalize (Node.mk it'.offer.call it'.offer.rule it'.offer.needs it'.catchAll it'.priority
      (k.side == .northSouth) #[]) = node
    have h1 := addNode_tame st k node
    generalize st.addNode k node = a at h1 ⊢
    obtain ⟨i, st1⟩ := a
    dsimp only at h1 ⊢
    have h2 := foldl_report_tame (tieAt (Dispatch.of sys.situations)
      ((expansion r.state r.tiers).next r.state it')) (fun t => { t with path := extend path it'.offer.call }) st1
    generalize (tieAt (Dispatch.of sys.situations) ((expansion r.state r.tiers).next r.state it')).foldl _ st1 = st2 at h2 ⊢
    have hrec2 : RecOk sys (RootB sys) st2 := h2.recOk sys (h1.recOk sys hrec)
    have h3 : ∃ children st3, stepTo f fuel (Next.ofPure sys (Dispatch.of sys.situations)
        ((expansion r.state r.tiers).next r.state it')) (extend path it'.offer.call) st2 = (children, st3) ∧
        Grows st2 st3 ∧ NewGood sys st2 st3 ∧
        (∀ q, Next.ofPure sys (Dispatch.of sys.situations) ((expansion r.state r.tiers).next r.state it') = .pos q →
          st3.done.contains q.slot = true) ∧ RecOk sys (RootB sys) st3 := by
      generalize hx : Next.ofPure sys (Dispatch.of sys.situations) ((expansion r.state r.tiers).next r.state it') = x
      cases x with
      | pos q =>
        obtain ⟨hq, hqd, hql⟩ := proper_ofPure sys hr hit hx
        obtain ⟨g, hc, hng, hrc⟩ := hw q (extend path it'.offer.call) st2 hq hql (by omega)
          (wr_succ sys hn hr hwr ⟨it', hit, hx⟩) hrec2
        exact ⟨_, _, rfl, g, hng, fun q' hq' => by cases hq'; exact hc, hrc⟩
      | capped => exact ⟨_, _, rfl, (cap_tame _ _).1, (cap_tame _ _).newGood sys, (fun _ h => by cases h),
          (cap_tame _ _).recOk sys hrec2⟩
      | ends => exact ⟨_, _, rfl, Grows.refl _, NewGood.refl sys _, (fun _ h => by cases h), hrec2⟩
    obtain ⟨children, st3, he, g3, n3, c3, hrec3⟩ := h3
    rw [he]
    dsimp only
    have h4 := setChildren_tame st3 i children
    obtain ⟨g5, n5, c5, r5⟩ := ih (ids.push i) (st3.setChildren i children) (fun c hc => hsub c (List.mem_cons_of_mem _ hc))
      (h4.recOk sys hrec3)
    have g14 := (h1.trans h2)
    have g34 := g3.trans h4.1
    refine ⟨g14.1.trans (g34.trans g5), ?_, ?_, r5⟩
    · exact NewGood.trans sys (NewGood.trans sys (g14.newGood sys) (NewGood.trans sys n3 (h4.newGood sys) h4.1) g34) n5 g5
    · intro c hc q hq
      rcases List.mem_cons.mp hc with rfl | hc
      · exact g5.1 _ (h4.1.1 _ (c3 q hq))
      · exact c5 c hc q hq

/-- `f` gives, for a position as the walk makes them, the expansion of one in
its slot. `build`'s fetch meets it: the pool works each expansion out by
`expandAt` at its `source`, a position the walk goes to, and `ofSlot` stops
`build` with an error where the source is not of the slot asked for. -/
def FetchOk : Prop :=
  ∀ p, Proper sys p → ∃ r, Proper sys r ∧ r.slot = p.slot ∧ Id.run (f p) = expandAt sys (Dispatch.of sys.situations) r

theorem depth_of_slot {p r : Pos} (hp : Proper sys p) (hr : Proper sys r) (h : r.slot = p.slot) :
    r.state.depth = p.state.depth := by
  have hk : key r.state = key p.state := by
    have := congrArg Prod.fst h; rw [hr.2.2, hp.2.2] at this; exact this
  exact congrArg State.depth (agree_of_key hr.1.inv hp.1.inv hk).1
    |>.trans rfl |> fun h => by simpa [State.strip] using h

theorem walk_ok (hn : sys.noNames = true) (hf : FetchOk f sys) : ∀ fuel, WalkOk f sys fuel := by
  intro fuel
  induction fuel with
  | zero => intro p path st _ hd hf0 _ _; omega
  | succ fuel ih =>
    intro p path st hp hd hfu hwr hrec
    rw [walkFrom_run]
    rcases hlook : st.done[p.slot]? with _ | ids
    · obtain ⟨r, hr, hrs, hfr⟩ := hf p hp
      have hrd := depth_of_slot sys hp hr hrs
      simp only [hfr]
      generalize hst1 : ({ st with done := st.done.insert p.slot #[] } : Walk).note
        (expandAt sys (Dispatch.of sys.situations) r).checked path = st1
      have t1 := note_tame ({ st with done := st.done.insert p.slot #[] } : Walk)
        (expandAt sys (Dispatch.of sys.situations) r).checked path
      have hn1 := note_has ({ st with done := st.done.insert p.slot #[] } : Walk)
        (expandAt sys (Dispatch.of sys.situations) r).checked path
      rw [hst1] at t1 hn1
      have g01 : Grows st st1 :=
        Grows.trans (b := ({ st with done := st.done.insert p.slot #[] } : Walk))
          ⟨fun x h => by simp [h], fun _ h => h⟩ t1.1
      have hd1 : st1.done = st.done.insert p.slot #[] := t1.2
      have hwr' : WR sys r.slot := by rw [hrs]; exact hwr
      have hrec1 : RecOk sys (RootB sys) st1 := by
        rw [← hst1]
        refine recOk_note sys hn hrec hr (st.done.insert p.slot #[]) (fun x hx => ?_) hwr' (fun x => ?_) path
        · rcases (contains_insert_iff _ _ _ _).mp hx with h | h
          · exact .inr (h.symm.trans hrs.symm)
          · exact .inl h
        · rw [contains_insert_iff, hrs]
          unfold Noted
          constructor
          · rintro ((h | h) | h)
            · exact .inr h.symm
            · exact .inl (.inl h)
            · exact .inl (.inr h)
          · rintro ((h | h) | h)
            · exact .inl (.inr h)
            · exact .inr h
            · exact .inl (.inl h.symm)
      obtain ⟨g2, n2, c2, r2⟩ := nodes_ok f sys hn ih hr hwr' (by omega) p.slot.1 path
        (expandAt sys (Dispatch.of sys.situations) r).calls #[] st1 (fun _ h => h) hrec1
      generalize ((nodesFrom f fuel p.slot.1 path (expandAt sys (Dispatch.of sys.situations) r).calls #[]).run st1) = res
        at g2 n2 c2 r2 ⊢
      obtain ⟨ids, st2⟩ := res
      dsimp only at g2 n2 c2 r2 ⊢
      obtain ⟨g3, hc3⟩ := finish_grows st2 p path ids (expandAt sys (Dispatch.of sys.situations) r).dealt
      have hd3 := finish_done st2 p path ids (expandAt sys (Dispatch.of sys.situations) r).dealt
      have hp2 : st2.done.contains p.slot = true := g2.1 _ (by rw [hd1, contains_insert_iff]; exact .inl rfl)
      refine ⟨g01.trans (g2.trans g3), hc3, ?_, recOk_finish sys r2 hp2 _ _ _⟩
      intro x hx hx0
      rw [hd3, contains_insert_iff] at hx
      by_cases hxp : p.slot = x
      · subst hxp
        refine ⟨r, hr, hrs, fun q ⟨it, hit, hq⟩ => ?_, fun dg hdg => ?_⟩
        · have hmem : (it, Next.ofPure sys (Dispatch.of sys.situations) ((expansion r.state r.tiers).next r.state it),
              tieAt (Dispatch.of sys.situations) ((expansion r.state r.tiers).next r.state it)) ∈
              (expandAt sys (Dispatch.of sys.situations) r).calls := by
            rw [calls_expandAt]; exact List.mem_map.mpr ⟨it, Array.mem_toList_iff.mpr hit, rfl⟩
          exact g3.1 _ (c2 _ hmem q hq)
        · exact (g2.trans g3).2 _ (hn1 dg hdg)
      · rcases hx with hx | hx
        · exact absurd hx hxp
        · cases h1 : st1.done.contains x
          · exact (n2 x hx h1).grow sys g3
          · rw [hd1, contains_insert_iff] at h1
            rcases h1 with h1 | h1
            · exact absurd h1 hxp
            · rw [h1] at hx0; cases hx0
    · dsimp only
      have t := revisit_tame st p path ids
      refine ⟨t.1, ?_, t.newGood sys, t.recOk sys hrec⟩
      rw [t.2.1, Std.HashMap.contains_eq_isSome_getElem?, hlook]; rfl

/-- The walk from the root, each expansion from `f`. -/
def walkWith : Walk :=
  let s := State.start .north
  let ts := sys.tiersIn (Dispatch.of sys.situations) s
  let root : Pos := ⟨s, ts, (key s, situationKey ts)⟩
  let ex := Id.run (f root)
  ((nodesFrom f (sys.maxDepth + 1) root.slot.1 "" ex.calls #[]).run (({} : Walk).note ex.checked "")).2

/-- Every slot the walk works out is worked out fully, every position it can
go to has its slot worked out, and the root's checks are reported. -/
theorem walkWith_spec (hn : sys.noNames = true) (hf : FetchOk f sys) :
    (∀ x, (walkWith f sys).done.contains x = true → Good sys (walkWith f sys) x) ∧
    (∀ q, Walked sys q → (walkWith f sys).done.contains q.slot = true) ∧
    RecOk sys (RootB sys) (walkWith f sys) ∧
    ∃ r, Proper sys r ∧ r.slot = (rootPos sys).slot ∧
      ∀ dg ∈ (expansion r.state r.tiers).checked.diagnostics, (walkWith f sys).reported.contains (dkey dg) = true := by
  obtain ⟨r0, hr0, hrs0, hf0⟩ := hf (rootPos sys) (proper_root sys)
  have hd0 : r0.state.depth = 0 := depth_of_slot sys (proper_root sys) hr0 hrs0
  have hw := walk_ok f sys hn hf (sys.maxDepth + 1)
  have t0 := note_tame ({} : Walk) (expandAt sys (Dispatch.of sys.situations) r0).checked ""
  have hn0 := note_has ({} : Walk) (expandAt sys (Dispatch.of sys.situations) r0).checked ""
  have hrec0 : RecOk sys (RootB sys) (({} : Walk).note (expandAt sys (Dispatch.of sys.situations) r0).checked "") := by
    have hempty : RecOk sys (fun _ => False) ({} : Walk) := by
      refine ⟨⟨⟨by simp, fun k i h => by simp at h, fun k _ x hx => by simp at hx⟩,
        ⟨by simp, fun k i h => by simp at h, fun k _ x hx => by simp at hx⟩⟩, fun x h => by simp at h, fun k => ?_⟩
      simp [Records.Offered, Records.Chosen, Records.HasElse, Records.Needed, Records.THas, Records.TFlag, Noted]
    exact recOk_note sys hn hempty hr0 {} (fun x h => by simp at h) (by rw [hrs0]; exact .inl rfl)
      (fun x => by simp only [Noted, RootB, hrs0]; simp) ""
  obtain ⟨g, nw, cw, rw0⟩ := nodes_ok f sys hn hw hr0 (by rw [hrs0]; exact .inl rfl) (by omega) (rootPos sys).slot.1 ""
    (expandAt sys (Dispatch.of sys.situations) r0).calls #[]
    (({} : Walk).note (expandAt sys (Dispatch.of sys.situations) r0).checked "") (fun _ h => h) hrec0
  have hW : walkWith f sys = ((nodesFrom f (sys.maxDepth + 1) (rootPos sys).slot.1 ""
      (expandAt sys (Dispatch.of sys.situations) r0).calls #[]).run
      (({} : Walk).note (expandAt sys (Dispatch.of sys.situations) r0).checked "")).2 := by
    unfold walkWith; rw [← hf0]; rfl
  rw [← hW] at g nw cw rw0
  have hgood : ∀ x, (walkWith f sys).done.contains x = true → Good sys (walkWith f sys) x := by
    intro x hx
    refine nw x hx ?_
    rw [t0.2]; simp
  have hsucc0 : ∀ q, Succ sys r0 q → (walkWith f sys).done.contains q.slot = true := by
    intro q ⟨it, hit, hq⟩
    have hmem : (it, Next.ofPure sys (Dispatch.of sys.situations) ((expansion r0.state r0.tiers).next r0.state it),
        tieAt (Dispatch.of sys.situations) ((expansion r0.state r0.tiers).next r0.state it)) ∈
        (expandAt sys (Dispatch.of sys.situations) r0).calls := by
      rw [calls_expandAt]; exact List.mem_map.mpr ⟨it, Array.mem_toList_iff.mpr hit, rfl⟩
    exact cw _ hmem q hq
  refine ⟨hgood, fun q hq => ?_, rw0, r0, hr0, hrs0, fun dg hdg => g.2 _ (hn0 dg hdg)⟩
  induction hq with
  | root h =>
    obtain ⟨q'', h1, h2⟩ := succ_share sys hn (proper_root sys) hr0 hrs0 h
    rw [← h2]; exact hsucc0 _ h1
  | step _ h ih =>
    rename_i q q' hw'
    obtain ⟨r, hr, hrs, hs, -⟩ := hgood _ ih
    have hq : Proper sys q := hw'.proper sys
    obtain ⟨q'', h1, h2⟩ := succ_share sys hn hq hr hrs h
    rw [← h2]; exact hs _ h1

/-- The walk reports the checks of every position it can go to, given
expansions each of a position in the slot asked for. -/
theorem walkWith_checks (hn : sys.noNames = true) (hf : FetchOk f sys) {q : Pos} (hq : Walked sys q) :
    ∀ dg ∈ (expansion q.state q.tiers).checked.diagnostics, (walkWith f sys).reported.contains (dkey dg) = true := by
  obtain ⟨hgood, hdone, -⟩ := walkWith_spec f sys hn hf
  obtain ⟨r, hr, hrs, -, hd⟩ := hgood _ (hdone q hq)
  rw [← expansion_of_slot sys hn (hq.proper sys) hr hrs]
  exact hd

/-! ## Reported diagnostics are in the graph -/

/-- Every key `st` reported is of a diagnostic in its graph. -/
def DiagOk (st : Walk) : Prop := ∀ k, st.reported.contains k = true → ∃ d ∈ st.graph.diagnostics, dkey d = k

theorem DiagOk.of_same {st st' : Walk} (h : DiagOk st) (hr : st'.reported = st.reported)
    (hd : st'.graph.diagnostics = st.graph.diagnostics) : DiagOk st' := by
  intro k hk
  rw [hr] at hk
  rw [hd]
  exact h k hk

theorem report_diagOk {st : Walk} (h : DiagOk st) (d : Diagnostic) : DiagOk (st.report d) := by
  unfold Walk.report
  dsimp only
  split
  · exact h
  · intro k hk
    simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hk
    rcases hk with hk | hk
    · exact ⟨d, Array.mem_push_self, hk⟩
    · obtain ⟨d', hd', hk'⟩ := h k hk
      exact ⟨d', Array.mem_push_of_mem _ hd', hk'⟩

theorem foldl_report_diagOk {α : Type} (l : List α) (g : α → Diagnostic) {st : Walk} (h : DiagOk st) :
    DiagOk (l.foldl (fun st t => st.report (g t)) st) := by
  induction l generalizing st with
  | nil => exact h
  | cons a l ih => exact ih (report_diagOk h (g a))

theorem note_diagOk {st : Walk} (h : DiagOk st) (c : Checked) (path : String) : DiagOk (st.note c path) := by
  unfold Walk.note
  have := foldl_report_diagOk c.diagnostics.toList (fun d => { d with path }) h
  rw [Array.foldl_toList] at this
  exact this

theorem gap_same (st : Walk) (p : Pos) (path : String) (dealt : Unit → Bool) :
    (st.gap p path dealt).reported = st.reported ∧ (st.gap p path dealt).graph.diagnostics = st.graph.diagnostics := by
  unfold Walk.gap
  split
  · exact ⟨rfl, rfl⟩
  · dsimp only; split <;> exact ⟨rfl, rfl⟩

theorem revisit_diagOk {st : Walk} (h : DiagOk st) (p : Pos) (path : String) (ids : Array Nat) :
    DiagOk (st.revisit p path ids) := by
  unfold Walk.revisit
  dsimp only
  split
  · exact h.of_same (gap_same _ _ _ _).1 (gap_same _ _ _ _).2
  · exact h

theorem finish_diagOk {st : Walk} (h : DiagOk st) (p : Pos) (path : String) (ids : Array Nat) (dealt : Bool) :
    DiagOk (st.finish p path ids dealt) := by
  unfold Walk.finish
  dsimp only
  split
  · exact h.of_same (gap_same _ _ _ _).1 (gap_same _ _ _ _).2
  · exact h

theorem addNode_diagOk {st : Walk} (h : DiagOk st) (k : Key) (node : Node) : DiagOk (st.addNode k node).2 := by
  unfold Walk.addNode
  split <;> exact h

/-- What `nodesFrom` keeps of `DiagOk`, given that `walkFrom` one call deeper
keeps it. -/
theorem nodes_diagOk {fuel : Nat} (hw : ∀ p path st, DiagOk st → DiagOk ((walkFrom f fuel p path).run st).2)
    (k : Key) (path : String) :
    ∀ (calls : List (Item × Next × List Diagnostic)) (ids : Array Nat) (st : Walk), DiagOk st →
    DiagOk ((nodesFrom f fuel k path calls ids).run st).2 := by
  intro calls
  induction calls with
  | nil => intro ids st hs; rw [nodesFrom_nil]; exact hs
  | cons c rest ih =>
    intro ids st hs
    obtain ⟨it, nx, tie⟩ := c
    rw [nodesFrom_cons]
    dsimp only
    have h1 := addNode_diagOk hs k (Node.mk it.offer.call it.offer.rule it.offer.needs it.catchAll it.priority
      (k.side == .northSouth) #[])
    generalize st.addNode k _ = a at h1 ⊢
    obtain ⟨i, st1⟩ := a
    dsimp only at h1 ⊢
    have h2 := foldl_report_diagOk tie (fun t => { t with path := extend path it.offer.call }) h1
    generalize tie.foldl _ st1 = st2 at h2 ⊢
    have h3 : DiagOk (stepTo f fuel nx (extend path it.offer.call) st2).2 := by
      cases nx with
      | pos q => exact hw q _ st2 h2
      | capped => exact h2
      | ends => exact h2
    generalize stepTo f fuel nx (extend path it.offer.call) st2 = r at h3 ⊢
    obtain ⟨children, st3⟩ := r
    exact ih _ _ h3

theorem walk_diagOk : ∀ fuel p path st, DiagOk st → DiagOk ((walkFrom f fuel p path).run st).2 := by
  intro fuel
  induction fuel with
  | zero => intro p path st hs; rw [walkFrom_zero]; exact hs
  | succ fuel ih =>
    intro p path st hs
    rw [walkFrom_run]
    rcases st.done[p.slot]? with _ | ids
    · dsimp only
      have h1 := note_diagOk (st := { st with done := st.done.insert p.slot #[] }) hs (f p).run.checked path
      have h2 := nodes_diagOk f ih p.slot.1 path (f p).run.calls #[] _ h1
      generalize (nodesFrom f fuel p.slot.1 path _ #[]).run _ = res at h2 ⊢
      exact finish_diagOk h2 _ _ _ _
    · exact revisit_diagOk hs _ _ _

/-- Every key the walk from the root reported is of a diagnostic in its graph. -/
theorem walkWith_diagOk : DiagOk (walkWith f sys) := by
  apply nodes_diagOk f (walk_diagOk f _)
  exact note_diagOk (fun k hk => by simp at hk) _ _

/-- The checks of the root and of every position the walk can go to are in
the walk's graph, by level, message and place. -/
theorem walkWith_reports (hn : sys.noNames = true) (hf : FetchOk f sys) {q : Pos}
    (hq : q = rootPos sys ∨ Walked sys q) :
    ∀ dg ∈ (expansion q.state q.tiers).checked.diagnostics,
      ∃ d ∈ (walkWith f sys).graph.diagnostics, dkey d = dkey dg := by
  intro dg hdg
  apply walkWith_diagOk f sys
  rcases hq with rfl | hq
  · obtain ⟨-, -, -, r, hr, hrs, hd⟩ := walkWith_spec f sys hn hf
    rw [← expansion_of_slot sys hn (proper_root sys) hr hrs] at hdg
    exact hd dg hdg
  · exact walkWith_checks f sys hn hf hq dg hdg

/-- A slot whose checks the walk noted is one of the root or of a position it
goes to, and the other way round. -/
theorem noted_iff (hn : sys.noNames = true) (hf : FetchOk f sys) (P : Checked → Prop) :
    (∃ x, Noted (RootB sys) (walkWith f sys) x ∧ CheckAt sys x P) ↔
      ∃ q, (q = rootPos sys ∨ Walked sys q) ∧ P (expansion q.state q.tiers).checked := by
  obtain ⟨-, hdone, ⟨-, hwr, -⟩, -⟩ := walkWith_spec f sys hn hf
  constructor
  · rintro ⟨x, hx, r, hr, rfl, hP⟩
    have hw : WR sys r.slot := by
      rcases hx with hx | hx
      · exact hwr _ hx
      · exact .inl hx
    rcases hw with hw | ⟨q, hq, hqs⟩
    · refine ⟨rootPos sys, .inl rfl, ?_⟩
      rwa [← expansion_of_slot sys hn (proper_root sys) hr hw]
    · refine ⟨q, .inr hq, ?_⟩
      rwa [← expansion_of_slot sys hn (hq.proper sys) hr hqs.symm]
  · rintro ⟨q, hq | hq, hP⟩
    · subst hq; exact ⟨_, .inr rfl, rootPos sys, proper_root sys, rfl, hP⟩
    · exact ⟨q.slot, .inl (hdone q hq), q, hq.proper sys, rfl, hP⟩

/-- Dead rules: the walk reports a rule, by its location `k`, as never chosen
exactly when the root or some position the walk goes to offers it and none
chooses it. -/
theorem walkWith_neverChosen (hn : sys.noNames = true) (hf : FetchOk f sys) (k : String) :
    (∃ u, (k, u) ∈ (walkWith f sys).records.neverChosen) ↔
      (∃ q, (q = rootPos sys ∨ Walked sys q) ∧ UsedP k (expansion q.state q.tiers).checked) ∧
      ¬ ∃ q, (q = rootPos sys ∨ Walked sys q) ∧ ChosenP k (expansion q.state q.tiers).checked := by
  obtain ⟨-, -, ⟨hi, -, hk⟩, -⟩ := walkWith_spec f sys hn hf
  rw [Records.neverChosen_iff hi, (hk k).1, (hk k).2.1, noted_iff f sys hn hf, noted_iff f sys hn hf]

/-- `else` never needed: the walk reports a bare `else`, by its location `k`,
exactly when the root or some position the walk goes to has it and none
needs it. -/
theorem walkWith_neverNeeded (hn : sys.noNames = true) (hf : FetchOk f sys) (k : String) :
    (∃ c p, (k, c, p) ∈ (walkWith f sys).records.neverNeeded) ↔
      (∃ q, (q = rootPos sys ∨ Walked sys q) ∧ ElseP k (expansion q.state q.tiers).checked) ∧
      ¬ ∃ q, (q = rootPos sys ∨ Walked sys q) ∧ NeededP k (expansion q.state q.tiers).checked := by
  obtain ⟨-, -, ⟨hi, -, hk⟩, -⟩ := walkWith_spec f sys hn hf
  rw [Records.neverNeeded_iff hi, (hk k).2.2.1, (hk k).2.2.2, noted_iff f sys hn hf, noted_iff f sys hn hf]

/-- Expansions worked out at the position asked for meet `FetchOk`. -/
theorem fetchOk_expandAt : FetchOk (fun p => pure (expandAt sys (Dispatch.of sys.situations) p)) sys :=
  fun p hp => ⟨p, hp, rfl, rfl⟩

end Spec

end Bid.Build
