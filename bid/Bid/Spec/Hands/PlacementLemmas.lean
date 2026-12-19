import Bid.Spec.System
import Bid.Spec.Hands.UniverseLemmas

/-!
The placements proved complete: every hand's placement is one `placements`
lists for its class (`Spec.placement_mem`).

- `suitOption_mem`: a suit's strength and the bits of its ace, king and queen
  are an option `suitOptions` lists for its length.
- `step_mem`: each step of `placementsByStrength` keeps every placement so far
  under the strength so far, and its grouping leaves one entry per strength
  (`groups_nodup`), so `placementsAt` finds it.
-/

namespace Bid
namespace Classes

/-- The honours of a suit with their bits, as `suitOptions` lists them. -/
def honourBits : List (Rank × Nat) := [(Rank.ace, Held.ace), (.king, Held.king), (.queen, Held.queen), (.jack, 0)]

/-- The sets of honours a suit can hold, with their bits. -/
def bitSets : List (List (Rank × Nat)) := honourBits.foldr (fun h acc => acc ++ acc.map (h :: ·)) [[]]

/-- What a set of honours comes to, and its bits. -/
def optionOf (held : List (Rank × Nat)) : Strength × Nat :=
  (⟨(held.map (·.1.hcp)).sum, (held.filter (·.1 == .ace)).length, (held.filter (·.1 == .king)).length⟩,
    (held.map (·.2)).foldl (· ||| ·) 0)

theorem suitOptions_eq (n : Nat) : suitOptions n =
    ((bitSets.filter fun held => held.length ≤ n && n - held.length ≤ Strength.spots).map optionOf).eraseDups :=
  rfl

/-- The bits of a suit holding the honours `b` holds. -/
def bitsOf (b : Rank → Bool) : Nat :=
  (if b .ace then Held.ace else 0) + (if b .king then Held.king else 0) + (if b .queen then Held.queen else 0)

theorem filter_honourBits (b : Rank → Bool) :
    honourBits.filter (fun x => b x.1) ∈ bitSets ∧
      optionOf (honourBits.filter fun x => b x.1) = (strengthOf (honours.filter b), bitsOf b) ∧
      (honourBits.filter fun x => b x.1).length = (honours.filter b).length := by
  cases ha : b .ace <;> cases hk : b .king <;> cases hq : b .queen <;> cases hj : b .jack <;>
    simp [honourBits, honours, List.filter, ha, hk, hq, hj, optionOf, strengthOf, bitsOf, bitSets,
      Held.ace, Held.king, Held.queen, Rank.hcp] <;> decide

/-- A suit of distinct ranks: its strength and the bits of its honours are an
option `suitOptions` lists for its length. -/
theorem suitOption_mem {R : List Rank} (hR : R.Nodup) :
    (strengthOf R, bitsOf fun r => decide (r ∈ R)) ∈ suitOptions R.length := by
  obtain ⟨hm, ho, hl⟩ := filter_honourBits fun r => decide (r ∈ R)
  rw [suitOptions_eq, List.mem_eraseDups, List.mem_map, strengthOf_held hR]
  refine ⟨_, List.mem_filter.mpr ⟨hm, ?_⟩, ho⟩
  have hl' := List.length_eq_countP_add_countP isHonour (l := R)
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at hl'
  have hh : (heldOf R).length = (R.filter isHonour).length := (hon_perm hR).length_eq.symm
  have := spots_le hR
  have e : (R.filter fun a => decide ¬isHonour a = true) = R.filter fun r => !isHonour r := by
    congr 1
  rw [e] at hl'
  have hs : Strength.spots = 9 := rfl
  have hl2 : (honourBits.filter fun x => decide (x.1 ∈ R)).length = (heldOf R).length := hl
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- Strengths, each with the placements so far that come to it. -/
abbrev Groups := List (Strength × List (List Nat))

/-- One step of `placementsByStrength`'s grouping. -/
def group : Groups → Strength × List (List Nat) → Groups := fun out (s, helds) =>
  match out.find? (·.1 == s) with
  | some _ => out.map fun (s', hs) => if s' == s then (s', hs ++ helds.filter (!hs.contains ·)) else (s', hs)
  | none => out ++ [(s, helds.eraseDups)]

/-- One step of `placementsByStrength`: the suit of `n` cards added. -/
def step (acc : Groups) (n : Nat) : Groups :=
  (acc.flatMap fun (s, helds) => (suitOptions n).map fun (t, h) => (s.add t, helds.map (· ++ [h]))).foldl group []

theorem placementsByStrength_eq (shape : BySuit Nat) :
    placementsByStrength shape = shape.toList.foldl step [(⟨0, 0, 0⟩, [[]])] := rfl

theorem group_keys (out : Groups) (x : Strength × List (List Nat)) (h : (out.map (·.1)).Nodup) :
    ((group out x).map (·.1)).Nodup := by
  obtain ⟨s, helds⟩ := x
  simp only [group]
  split
  · rw [List.map_map]
    have hf : ∀ e ∈ out, ((fun x : Strength × List (List Nat) => x.1) ∘
        fun (e : Strength × List (List Nat)) => match e with
          | (s', hs) => if (s' == s) = true then (s', hs ++ helds.filter (!hs.contains ·)) else (s', hs)) e = e.1 := by
      intro ⟨a, b⟩ _
      simp only [Function.comp_apply]
      split <;> rfl
    rw [List.map_congr_left hf]
    exact h
  · rename_i hn
    rw [List.find?_eq_none] at hn
    rw [List.map_append, List.nodup_append]
    refine ⟨h, by simp, ?_⟩
    intro a ha b hb heq
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    exact hn e he (by simp [heq, hb])

theorem group_keep (out : Groups) (x : Strength × List (List Nat)) {e : Strength × List (List Nat)} (he : e ∈ out)
    {l : List Nat} (hl : l ∈ e.2) : ∃ e' ∈ group out x, e'.1 = e.1 ∧ l ∈ e'.2 := by
  obtain ⟨s, helds⟩ := x
  simp only [group]
  split
  · obtain ⟨a, b⟩ := e
    refine ⟨_, List.mem_map_of_mem he, ?_⟩
    simp only
    split
    · exact ⟨rfl, List.mem_append_left _ hl⟩
    · exact ⟨rfl, hl⟩
  · exact ⟨e, List.mem_append_left _ he, rfl, hl⟩

theorem group_hit (out : Groups) (x : Strength × List (List Nat)) {l : List Nat} (hl : l ∈ x.2) :
    ∃ e' ∈ group out x, e'.1 = x.1 ∧ l ∈ e'.2 := by
  obtain ⟨s, helds⟩ := x
  simp only [group]
  split
  · rename_i e0 hf
    have h0 := List.mem_of_find?_eq_some hf
    have hk := List.find?_some hf
    obtain ⟨a, b⟩ := e0
    simp only [beq_iff_eq] at hk
    subst hk
    refine ⟨_, List.mem_map_of_mem h0, ?_⟩
    simp only [beq_self_eq_true, ↓reduceIte, List.mem_append, List.mem_filter, Bool.not_eq_true', true_and]
    by_cases hc : b.contains l = true
    · exact .inl (List.contains_iff_mem.mp hc)
    · exact .inr ⟨hl, by simpa using hc⟩
  · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl, List.mem_eraseDups.mpr hl⟩

theorem groups_nodup (xs : Groups) (out : Groups) (h : (out.map (·.1)).Nodup) :
    ((xs.foldl group out).map (·.1)).Nodup := by
  induction xs generalizing out with
  | nil => exact h
  | cons x xs ih => exact ih _ (group_keys out x h)

theorem groups_keep (xs : Groups) (out : Groups) {e : Strength × List (List Nat)} (he : e ∈ out)
    {l : List Nat} (hl : l ∈ e.2) : ∃ e' ∈ xs.foldl group out, e'.1 = e.1 ∧ l ∈ e'.2 := by
  induction xs generalizing out e with
  | nil => exact ⟨e, he, rfl, hl⟩
  | cons x xs ih =>
    obtain ⟨e1, h1, hk, hl1⟩ := group_keep out x he hl
    obtain ⟨e2, h2, hk2, hl2⟩ := ih _ h1 hl1
    exact ⟨e2, h2, hk2.trans hk, hl2⟩

theorem groups_hit (xs : Groups) (out : Groups) {x : Strength × List (List Nat)} (hx : x ∈ xs)
    {l : List Nat} (hl : l ∈ x.2) : ∃ e' ∈ xs.foldl group out, e'.1 = x.1 ∧ l ∈ e'.2 := by
  induction xs generalizing out with
  | nil => cases hx
  | cons y xs ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · obtain ⟨e1, h1, hk, hl1⟩ := group_hit out x hl
      obtain ⟨e2, h2, hk2, hl2⟩ := groups_keep xs _ h1 hl1
      exact ⟨e2, h2, hk2.trans hk, hl2⟩
    · exact ih _ hx

theorem step_nodup (acc : Groups) (n : Nat) : ((step acc n).map (·.1)).Nodup :=
  groups_nodup _ [] (by simp)

/-- A step keeps each placement so far, with the bits of the new suit, under
the strength so far plus the new suit's. -/
theorem step_mem {acc : Groups} {n : Nat} {s : Strength} {helds : List (List Nat)} (he : (s, helds) ∈ acc)
    {l : List Nat} (hl : l ∈ helds) {t : Strength} {b : Nat} (ho : (t, b) ∈ suitOptions n) :
    ∃ e ∈ step acc n, e.1 = s.add t ∧ l ++ [b] ∈ e.2 := by
  apply groups_hit _ [] (x := (s.add t, helds.map (· ++ [b])))
  · rw [List.mem_flatMap]
    exact ⟨(s, helds), he, List.mem_map.mpr ⟨(t, b), ho, rfl⟩⟩
  · exact List.mem_map_of_mem hl

theorem find?_key {L : Groups} (hn : (L.map (·.1)).Nodup) {e : Strength × List (List Nat)} (he : e ∈ L)
    {k : Strength} (hk : e.1 = k) : L.find? (·.1 == k) = some e := by
  induction L with
  | nil => cases he
  | cons a L ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.find?_cons]
    by_cases ha : a.1 = k
    · simp only [ha, beq_self_eq_true]
      rcases List.mem_cons.mp he with rfl | he
      · rfl
      · exact absurd (List.mem_map.mpr ⟨e, he, hk.trans ha.symm⟩) hn.1
    · have hb : (a.1 == k) = false := by simpa using ha
      simp only [hb]
      rcases List.mem_cons.mp he with rfl | he
      · exact absurd hk ha
      · exact ih hn.2 he

theorem holds_iff (h : Hand) (s : Suit) (r : Rank) : h.holds ⟨s, r⟩ = decide (r ∈ ranksIn h s) := by
  unfold ranksIn inSuit Hand.holds
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem, decide_eq_true_iff]
  simp only [List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · intro hm; exact ⟨⟨s, r⟩, ⟨hm, rfl⟩, rfl⟩
  · rintro ⟨⟨s', r'⟩, ⟨hm, hs⟩, hr⟩
    simp only at hs hr
    subst hs hr
    exact hm

/-- The bits of a hand's honours in a suit, and its strength there, are an
option `suitOptions` lists for its length there. -/
theorem suit_mem (h : Hand) (s : Suit) :
    (suitStrength h s, bitsOf fun r => h.holds ⟨s, r⟩) ∈ suitOptions (h.length s) := by
  have := suitOption_mem (ranksIn_nodup h s)
  rw [ranksIn_length] at this
  simp only [holds_iff]
  exact this

end Classes

open Classes in
/-- Every hand's placement is one `placements` lists for its class. -/
theorem Spec.placement_mem (h : Hand) : Spec.placement h ∈ placements h.toClass := by
  unfold placements placementsAt
  rw [placementsByStrength_eq]
  have e0 : ((⟨0, 0, 0⟩ : Strength), [([] : List Nat)]) ∈ ([(⟨0, 0, 0⟩, [[]])] : Groups) := List.mem_singleton_self _
  obtain ⟨e1, h1, k1, l1⟩ := step_mem e0 (List.mem_singleton_self _) (suit_mem h .clubs)
  obtain ⟨a1, b1⟩ := e1
  obtain ⟨e2, h2, k2, l2⟩ := step_mem h1 l1 (suit_mem h .diamonds)
  obtain ⟨a2, b2⟩ := e2
  obtain ⟨e3, h3, k3, l3⟩ := step_mem h2 l2 (suit_mem h .hearts)
  obtain ⟨a3, b3⟩ := e3
  obtain ⟨e4, h4, k4, l4⟩ := step_mem h3 l3 (suit_mem h .spades)
  simp only at k1 k2 k3 k4
  subst k1 k2 k3
  have hkey : e4.1 = (⟨h.toClass.hcp, h.toClass.aces, h.toClass.kings⟩ : Strength) := by
    have hlen := count_by_suit h.cards (fun _ => true)
    have hhcp := sum_by_suit h.cards (·.rank.hcp)
    have hace := count_by_suit h.cards (·.rank == .ace)
    have hking := count_by_suit h.cards (·.rank == .king)
    rw [k4]
    simp only [Strength.add, Hand.toClass, Hand.hcp, Hand.aces, Hand.kings, Hand.count, Strength.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · rw [hhcp]; simp only [suitStrength_hcp]; omega
    · rw [hace]; simp only [suitStrength, strengthOf, suitStrength_count]; omega
    · rw [hking]; simp only [suitStrength, strengthOf, suitStrength_count]; omega
  have hshape : h.toClass.shape.toList = [h.length .clubs, h.length .diamonds, h.length .hearts, h.length .spades] :=
    rfl
  simp only [hshape, List.foldl_cons, List.foldl_nil]
  rw [find?_key (step_nodup _ _) h4 hkey]
  obtain ⟨a4, b4⟩ := e4
  simp only [List.mem_filterMap]
  refine ⟨_, l4, ?_⟩
  simp only [List.nil_append, List.cons_append, Option.some.injEq]
  rfl

end Bid
