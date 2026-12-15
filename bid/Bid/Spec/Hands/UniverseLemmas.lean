import Bid.Spec.Hands.Universe

/-!
The universe proved exact: a hand class is in `HandClass.all` exactly when some
hand has it (`mem_all_iff`).

- `toClass_mem`: every hand's class is in it. Each suit's ranks hold one of the
  honour sets `Strength.ofSuit` lists, with at most nine spots
  (`strengthOf_mem`), and `Strength.sums` keeps every sum of one strength from
  each list that a hand can hold (`add_mem_sums`).
- `witnesses`: `witness` finds a hand for every class in it, checked with
  `native_decide`, which trusts Lean's compiled code.
-/
namespace Bid
namespace Classes

/-- The honours, highest first. -/
def honours : List Rank := [.ace, .king, .queen, .jack]
/-- The spot cards, lowest first. -/
def spotRanks : List Rank := [.two, .three, .four, .five, .six, .seven, .eight, .nine, .ten]

/-- The honour sets a suit can hold, as `Strength.ofSuit` lists them. -/
def honourSets : List (List Rank) := honours.foldr (fun r acc => acc ++ acc.map (r :: ·)) [[]]

def strengthOf (held : List Rank) : Strength :=
  ⟨(held.map Rank.hcp).sum, (held.filter (· == .ace)).length, (held.filter (· == .king)).length⟩

/-- A suit of `n` cards in suit `s` holding honours `held`, the rest its lowest spots. -/
def suitCards (s : Suit) (n : Nat) (held : List Rank) : List Card :=
  (held ++ spotRanks.take (n - held.length)).map (⟨s, ·⟩)

/-- High-card points in one suit. -/
def suitHcp : Nat := (honours.map Rank.hcp).sum

/-- Honour sets for the suits left, of lengths `ns`, that hold `want` between them. -/
def search : List (Suit × Nat) → Strength → Option (List Card)
  | [], want => if want == ⟨0, 0, 0⟩ then some [] else none
  | (s, n) :: rest, want =>
    honourSets.findSome? fun held =>
      let t := strengthOf held
      if held.length ≤ n && n - held.length ≤ Strength.spots && t.hcp ≤ want.hcp && t.aces ≤ want.aces &&
          t.kings ≤ want.kings && want.hcp - t.hcp ≤ suitHcp * rest.length && want.aces - t.aces ≤ rest.length &&
          want.kings - t.kings ≤ rest.length then
        (search rest ⟨want.hcp - t.hcp, want.aces - t.aces, want.kings - t.kings⟩).map (suitCards s n held ++ ·)
      else none

/-- A hand of class `c`, found by search. -/
def witness (c : HandClass) : Option (List Card) :=
  search (Suit.all.map fun s => (s, c.shape.get s)) ⟨c.hcp, c.aces, c.kings⟩


theorem ofSuit_eq (n : Nat) : Strength.ofSuit n =
    ((honourSets.filter fun held => held.length ≤ n && n - held.length ≤ Strength.spots).map strengthOf).eraseDups :=
  rfl

/-- Every set of honours is one `honourSets` lists. -/
theorem filter_mem_honourSets (b : Rank → Bool) : honours.filter b ∈ honourSets := by
  unfold honours
  cases ha : b .ace <;> cases hk : b .king <;> cases hq : b .queen <;> cases hj : b .jack <;>
    simp [List.filter, ha, hk, hq, hj] <;> decide

def isHonour (r : Rank) : Bool := r ∈ honours

theorem sum_map_filter_hon (R : List Rank) :
    (R.map Rank.hcp).sum = ((R.filter isHonour).map Rank.hcp).sum := by
  induction R with
  | nil => rfl
  | cons r R ih =>
    cases r <;> simp [List.filter, isHonour, honours, Rank.hcp, ih]

theorem filter_rank_hon (R : List Rank) (r : Rank) (hr : isHonour r = true) :
    R.filter (· == r) = (R.filter isHonour).filter (· == r) := by
  rw [List.filter_filter]
  congr 1; funext x
  by_cases h : x = r
  · subst h; simp [hr]
  · simp [h]

/-- A suit's honours, highest first. -/
def heldOf (R : List Rank) : List Rank := honours.filter fun r => decide (r ∈ R)

theorem hon_perm {R : List Rank} (hR : R.Nodup) : (R.filter isHonour).Perm (heldOf R) := by
  unfold heldOf
  rw [List.perm_ext_iff_of_nodup (List.Pairwise.filter _ hR) (List.Pairwise.filter _ (by decide : honours.Nodup))]
  intro a
  simp only [List.mem_filter, isHonour, decide_eq_true_eq]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩

theorem strengthOf_held {R : List Rank} (hR : R.Nodup) : strengthOf R = strengthOf (heldOf R) := by
  have hp := hon_perm hR
  unfold strengthOf
  rw [sum_map_filter_hon R, filter_rank_hon R .ace rfl, filter_rank_hon R .king rfl,
    (hp.map Rank.hcp).sum_nat, (hp.filter _).length_eq, (hp.filter _).length_eq]

theorem spots_le {R : List Rank} (hR : R.Nodup) : (R.filter fun r => !isHonour r).length ≤ Strength.spots := by
  have := List.Nodup.length_le_of_subset (List.Pairwise.filter (fun r => !isHonour r) hR) (l₂ := spotRanks) (by
    intro r hr
    rw [List.mem_filter] at hr
    cases r <;> simp_all [isHonour, honours, spotRanks])
  exact this

/-- A suit of distinct ranks has a strength `ofSuit` lists for its length. -/
theorem strengthOf_mem {R : List Rank} (hR : R.Nodup) : strengthOf R ∈ Strength.ofSuit R.length := by
  rw [ofSuit_eq, List.mem_eraseDups, List.mem_map, strengthOf_held hR]
  refine ⟨heldOf R, List.mem_filter.mpr ⟨filter_mem_honourSets _, ?_⟩, rfl⟩
  have hl := List.length_eq_countP_add_countP isHonour (l := R)
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at hl
  have hh : (heldOf R).length = (R.filter isHonour).length := (hon_perm hR).length_eq.symm
  have := spots_le hR
  have e : (R.filter fun a => decide ¬isHonour a = true) = R.filter fun r => !isHonour r := by
    congr 1
  rw [e] at hl
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have : Strength.spots = 9 := rfl
  omega

/-- A strength a hand can hold: at most four aces and kings, at most the deck's HCP. -/
def Fits (t : Strength) : Prop := t.aces ≤ perRank ∧ t.kings ≤ perRank ∧ t.hcp ≤ Strength.deckHcp

theorem deckHcp_eq : Strength.deckHcp = 40 := by decide

theorem ofIndex_index {t : Strength} (h : Fits t) : Strength.ofIndex t.index = t := by
  obtain ⟨ha, hk, _⟩ := h
  obtain ⟨hc, a, k⟩ := t
  simp only [Strength.ofIndex, Strength.index, perRank] at *
  simp only [Strength.mk.injEq]
  omega

theorem index_lt {t : Strength} (h : Fits t) : t.index < Strength.indices := by
  obtain ⟨ha, hk, hh⟩ := h
  simp only [Strength.index, Strength.indices, perRank, deckHcp_eq] at *
  omega

theorem setStep_size (x : Strength) (ys : List Strength) (seen : Array Bool) :
    (ys.foldl (fun seen y => seen.set! (x.add y).index true) seen).size = seen.size := by
  induction ys generalizing seen with
  | nil => rfl
  | cons y ys ih => rw [List.foldl_cons, ih, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]

theorem setStep_keep (x : Strength) (ys : List Strength) (seen : Array Bool) {i : Nat} (hi : i < seen.size)
    (h : seen[i] = true) :
    ∃ hi', (ys.foldl (fun seen y => seen.set! (x.add y).index true) seen)[i]'hi' = true := by
  induction ys generalizing seen with
  | nil => exact ⟨hi, h⟩
  | cons y ys ih =>
    rw [List.foldl_cons]
    apply ih
    · simp only [Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds hi]; split <;> simp_all
    · rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact hi

theorem setStep_hit (x : Strength) (ys : List Strength) (seen : Array Bool) {y : Strength} (hy : y ∈ ys)
    (hi : (x.add y).index < seen.size) :
    ∃ hi', (ys.foldl (fun seen y => seen.set! (x.add y).index true) seen)[(x.add y).index]'hi' = true := by
  induction ys generalizing seen with
  | nil => cases hy
  | cons y' ys ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hy with rfl | hy
    · apply setStep_keep
      · simp only [Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds hi]; simp
      · rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact hi
    · apply ih _ hy
      rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact hi

theorem seen_size (xs ys : List Strength) (seen : Array Bool) :
    (xs.foldl (fun seen x => ys.foldl (fun seen y => seen.set! (x.add y).index true) seen) seen).size =
      seen.size := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, ih, setStep_size]

theorem seen_keep (xs ys : List Strength) (seen : Array Bool) {i : Nat} (hi : i < seen.size) (h : seen[i] = true) :
    ∃ hi', (xs.foldl (fun seen x => ys.foldl (fun seen y => seen.set! (x.add y).index true) seen) seen)[i]'hi'
      = true := by
  induction xs generalizing seen with
  | nil => exact ⟨hi, h⟩
  | cons x xs ih =>
    rw [List.foldl_cons]
    obtain ⟨hi', h'⟩ := setStep_keep x ys seen hi h
    exact ih _ hi' h'

theorem seen_hit (xs ys : List Strength) (seen : Array Bool) {x y : Strength} (hx : x ∈ xs) (hy : y ∈ ys)
    (hi : (x.add y).index < seen.size) :
    ∃ hi', (xs.foldl (fun seen x => ys.foldl (fun seen y => seen.set! (x.add y).index true) seen)
      seen)[(x.add y).index]'hi' = true := by
  induction xs generalizing seen with
  | nil => cases hx
  | cons x' xs ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · obtain ⟨hi', h'⟩ := setStep_hit x ys seen hy hi
      exact seen_keep xs ys _ hi' h'
    · exact ih _ hx (by rw [setStep_size]; exact hi)

/-- `sums` keeps every sum of one strength from each list that a hand can hold. -/
theorem add_mem_sums {xs ys : List Strength} {x y : Strength} (hx : x ∈ xs) (hy : y ∈ ys) (h : Fits (x.add y)) :
    x.add y ∈ Strength.sums xs ys := by
  unfold Strength.sums
  simp only
  have hlt := index_lt h
  obtain ⟨hi', hs⟩ := seen_hit xs ys (Array.replicate Strength.indices false) hx hy (by simpa using hlt)
  rw [List.mem_filterMap]
  refine ⟨(x.add y).index, List.mem_range.mpr hlt, ?_⟩
  generalize List.foldl _ (Array.replicate Strength.indices false) xs = arr at hi' hs ⊢
  rw [getElem!_pos arr _ hi', hs, ofIndex_index h]
  simp

/-- A suit's strength is at most one ace, one king and `suitHcp`. -/
theorem ofSuit_small {n : Nat} {t : Strength} (h : t ∈ Strength.ofSuit n) :
    t.aces ≤ 1 ∧ t.kings ≤ 1 ∧ t.hcp ≤ 10 := by
  rw [ofSuit_eq, List.mem_eraseDups, List.mem_map] at h
  obtain ⟨held, hm, rfl⟩ := h
  have hm := (List.mem_filter.mp hm).1
  have : ∀ held ∈ honourSets, (strengthOf held).aces ≤ 1 ∧ (strengthOf held).kings ≤ 1 ∧
      (strengthOf held).hcp ≤ 10 := by decide
  exact this held hm

/-- The cards of a suit, by suit. -/
def inSuit (l : List Card) (s : Suit) : List Card := l.filter (·.suit == s)

theorem sum_by_suit (l : List Card) (f : Card → Nat) :
    (l.map f).sum = ((inSuit l .clubs).map f).sum + ((inSuit l .diamonds).map f).sum +
      ((inSuit l .hearts).map f).sum + ((inSuit l .spades).map f).sum := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    obtain ⟨st, r⟩ := c
    cases st <;> simp [inSuit, ih] at * <;> omega

theorem count_by_suit (l : List Card) (p : Card → Bool) :
    (l.filter p).length = ((inSuit l .clubs).filter p).length + ((inSuit l .diamonds).filter p).length +
      ((inSuit l .hearts).filter p).length + ((inSuit l .spades).filter p).length := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    by_cases hp : p c <;> cases hs : c.suit <;> simp [inSuit, hp, hs, ih] at * <;> omega

/-- The ranks a hand holds in a suit. -/
def ranksIn (h : Hand) (s : Suit) : List Rank := (inSuit h.cards s).map (·.rank)

theorem ranksIn_nodup (h : Hand) (s : Suit) : (ranksIn h s).Nodup := by
  unfold ranksIn inSuit
  rw [List.Nodup, List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (List.Pairwise.filter _ h.nodup)
  intro a b ha hb hab heq
  simp only [List.mem_filter, beq_iff_eq] at ha hb
  obtain ⟨_, _⟩ := a; obtain ⟨_, _⟩ := b
  simp_all

theorem ranksIn_length (h : Hand) (s : Suit) : (ranksIn h s).length = h.length s := by
  simp [ranksIn, inSuit, Hand.length]

/-- The strength a hand holds in a suit. -/
def suitStrength (h : Hand) (s : Suit) : Strength := strengthOf (ranksIn h s)

theorem suitStrength_mem (h : Hand) (s : Suit) : suitStrength h s ∈ Strength.ofSuit (h.length s) := by
  rw [← ranksIn_length]; exact strengthOf_mem (ranksIn_nodup h s)

theorem suitStrength_hcp (h : Hand) (s : Suit) :
    (suitStrength h s).hcp = ((inSuit h.cards s).map (·.rank.hcp)).sum := by
  simp [suitStrength, strengthOf, ranksIn, Function.comp_def]

theorem suitStrength_count (h : Hand) (s : Suit) (r : Rank) :
    ((ranksIn h s).filter (· == r)).length = ((inSuit h.cards s).filter (·.rank == r)).length := by
  simp [ranksIn, List.filter_map, Function.comp_def]

theorem shape_mem {c d h s : Nat} (hs : c + d + h + s = handSize) : (⟨c, d, h, s⟩ : BySuit Nat) ∈ shapes := by
  unfold shapes
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  refine ⟨c, by omega, d, by omega, h, by omega, ?_⟩
  congr 1; omega

unseal HandClass.all in
theorem all_eq : HandClass.all = (shapes.flatMap fun shape =>
    (strengths shape).map fun s => (⟨shape, s.hcp, s.aces, s.kings⟩ : HandClass)).toArray := rfl

/-- Every hand's class is in the universe. -/
theorem toClass_mem (h : Hand) : h.toClass ∈ HandClass.all := by
  have hlen := count_by_suit h.cards (fun _ => true)
  rw [show h.cards.filter (fun _ => true) = h.cards from List.filter_eq_self.mpr (by simp), h.size] at hlen
  simp only [show ∀ l : List Card, l.filter (fun _ => true) = l from fun l => List.filter_eq_self.mpr (by simp)]
    at hlen
  have hhcp := sum_by_suit h.cards (·.rank.hcp)
  have hace := count_by_suit h.cards (·.rank == .ace)
  have hking := count_by_suit h.cards (·.rank == .king)
  have mc := suitStrength_mem h .clubs
  have md := suitStrength_mem h .diamonds
  have mh := suitStrength_mem h .hearts
  have ms := suitStrength_mem h .spades
  have sc := ofSuit_small mc
  have sd := ofSuit_small md
  have sh := ofSuit_small mh
  have ss := ofSuit_small ms
  rw [all_eq, List.mem_toArray, List.mem_flatMap]
  refine ⟨BySuit.ofFn h.length, shape_mem (by simp only [Hand.length]; exact hlen.symm), ?_⟩
  rw [List.mem_map]
  refine ⟨(((Strength.add ⟨0, 0, 0⟩ (suitStrength h .clubs)).add (suitStrength h .diamonds)).add
    (suitStrength h .hearts)).add (suitStrength h .spades), ?_, ?_⟩
  · unfold strengths
    simp only [BySuit.toList, BySuit.ofFn, List.foldl_cons, List.foldl_nil]
    have hf : ∀ k : Nat, k ≤ 4 → ∀ t : Strength, t.aces ≤ k → t.kings ≤ k → t.hcp ≤ 10 * k → Fits t := by
      intro k hk t ha hk' hh
      refine ⟨?_, ?_, ?_⟩ <;> simp only [perRank, deckHcp_eq] <;> omega
    simp only [Strength.add] at *
    refine add_mem_sums (add_mem_sums (add_mem_sums (add_mem_sums (List.mem_singleton_self _) mc ?_) md ?_) mh ?_)
      ms ?_ <;> apply hf 4 (by omega) <;> (try simp only [Strength.add]) <;> omega
  · simp only [Strength.add, Hand.toClass, Hand.hcp, Hand.aces, Hand.kings, Hand.count, HandClass.mk.injEq,
      true_and]
    refine ⟨?_, ?_, ?_⟩
    · rw [hhcp]; simp only [suitStrength_hcp]; omega
    · rw [hace]; simp only [suitStrength, strengthOf, suitStrength_count]; omega
    · rw [hking]; simp only [suitStrength, strengthOf, suitStrength_count]; omega

/-- The class of a list of cards, as `Hand.toClass` reduces a hand. -/
def classOf (cards : List Card) : HandClass :=
  ⟨BySuit.ofFn fun s => (cards.filter (·.suit == s)).length, (cards.map (·.rank.hcp)).sum,
    (cards.filter (·.rank == .ace)).length, (cards.filter (·.rank == .king)).length⟩

/-- `witness` finds a hand of class `c`. -/
def witnessOk (c : HandClass) : Bool :=
  match witness c with
  | some cards => decide cards.Nodup && cards.length == handSize && classOf cards == c
  | none => false

theorem witnesses : HandClass.all.all witnessOk = true := by native_decide

/-- A hand class is in the universe exactly when some hand has it. -/
theorem mem_all_iff (c : HandClass) : c ∈ HandClass.all ↔ ∃ h : Hand, h.toClass = c := by
  constructor
  · intro hc
    have hw := Array.all_eq_true_iff_forall_mem.mp witnesses c hc
    unfold witnessOk at hw
    split at hw
    · rename_i cards _
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
      obtain ⟨⟨hn, hl⟩, he⟩ := hw
      exact ⟨⟨cards, hn, hl⟩, he⟩
    · cases hw
  · rintro ⟨h, rfl⟩
    exact toClass_mem h

end Classes
end Bid
