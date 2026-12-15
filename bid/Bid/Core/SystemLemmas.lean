import Bid.Spec.System
import Bid.Core.Rule

/-!
`Core`'s execution proved to be what `Bid/Spec/System.lean` defines.

- `dealable_eq`, `partnerBounds_eq`: what the seat to call can be dealt, and
  what partner is known to hold.
- `offersAt_eq`: the offers at a state.
- `shownBy_offersAt`: the hands each call shows.
- `advance_eq`, `replay_eq`: the state after a call, and after an auction.
- `bid_eq`: the call `Spec.bid` makes with a hand is the call of `bidAfter`'s
  offer, which `bidc bid` answers.

The masks and classes are generalized before case splits, so no step computes
over the whole universe of classes.
-/

namespace Bid.Spec

open Bid Bid.Mask Bid.System

theorem least_eq (m : Nat) (metric : Metric) : ((spread m metric).map (·.1)).getD 0 = least m metric := by
  rw [spread_eq, least]
  cases valuesIn metric m <;> simp [List.min?_cons, List.max?_cons]

theorem shownFloor_eq (s : State) (others : List Seat) (metric : Metric) :
    s.shownFloor others metric = floor s others metric := by
  simp only [State.shownFloor, floor, least_eq]

/-- What `dealCeiling` admits, with the floors as `floor`. -/
theorem holds_dealCeiling (s : State) : s.dealCeiling.holds = fun c =>
    decide (c.hcp ≤ Strength.deckHcp - floor s [s.seat.lho, s.seat.partner, s.seat.rho] .hcp) &&
      decide (c.aces ≤ perRank - floor s [s.seat.lho, s.seat.partner, s.seat.rho] .aces) &&
      decide (c.kings ≤ perRank - floor s [s.seat.lho, s.seat.partner, s.seat.rho] .kings) := by
  funext c
  rw [State.dealCeiling, State.others, shownFloor_eq, shownFloor_eq, shownFloor_eq]
  simp only [Constraint.holds, Constraint.ofTerm, Term.holds, List.any_cons, List.any_nil, List.all_cons,
    List.all_nil, Bound.holds, Range.contains, Option.all_none, Option.all_some, Metric.measure, Int.ofNat_le,
    Bool.or_false, Bool.true_and, Bool.and_true, Bool.and_assoc]

theorem getD_map_false {α : Type} (o : Option α) (f : α → Bool) : (o.map f).getD false = o.any f := by
  cases o <;> rfl

theorem dealable_eq (s : State) (i : Nat) : s.dealable.testBit i = dealable s i := by
  rw [State.dealable, Nat.testBit_and, Constraint.fastMask_eq, Constraint.testBit_mask, holds_dealCeiling,
    getD_map_false, dealable]

/-! ## Partner's bounds -/

theorem spreadOf_of {vs : List Nat} {sp : Spread} (h : Spread.Of vs sp) : spreadOf vs = some sp := by
  obtain ⟨lo, hi, mid⟩ := sp
  obtain ⟨hlo, hhi, hmid, hbelow⟩ := h
  simp only at hlo hhi hmid hbelow
  have hall : (vs.filter (· ≤ hi)).length = vs.length := by
    rw [List.filter_eq_self.mpr]
    intro x hx
    simpa using (List.max?_eq_some_iff.mp hhi).2 x hx
  have hfind : (List.range (hi + 1)).find? (fun v => decide (2 * (vs.filter (· ≤ v)).length ≥ vs.length)) =
      some mid := by
    rw [List.find?_range_eq_some]
    refine ⟨by simpa using hmid, ?_, fun j hj => by simpa using hbelow j hj⟩
    rw [List.mem_range]
    refine Nat.lt_succ_of_le (Nat.le_of_not_lt fun hc => ?_)
    have := hbelow hi hc
    omega
  simp [spreadOf, hlo, hhi, hfind]

theorem ofFn_get {α : Type} (b : BySuit α) : BySuit.ofFn b.get = b := by
  cases b; rfl

/-- `Mask.bounds` is what the classes in the mask hold. -/
theorem bounds_eq_boundsOf (m : Nat) : Mask.bounds m = boundsOf m := by
  cases h : Mask.bounds m with
  | none =>
    have hn := (bounds_eq_none m).mp h
    simp [boundsOf, valuesIn, hn, spreadOf]
  | some B =>
    have hh := spreadOf_of (bounds_hcp h)
    have e1 : BySuit.ofFn (fun s => ((valuesIn (.length s) m).min?).getD 0) = B.minLength := by
      conv => rhs; rw [← ofFn_get B.minLength]
      congr 1; funext s; rw [bounds_minLength h s]; rfl
    have e2 : BySuit.ofFn (fun s => (spreadOf (valuesIn (.supportPoints s) m)).getD ⟨0, 0, 0⟩) = B.sp := by
      conv => rhs; rw [← ofFn_get B.sp]
      congr 1; funext s; rw [spreadOf_of (bounds_sp h s)]; rfl
    simp only [boundsOf, hh, e1, e2, ← bounds_qjFloors h, Option.pure_def]
    rfl

theorem bounds_congr {m m' : Nat} (h : ∀ i < HandClass.all.size, m.testBit i = m'.testBit i) :
    Mask.bounds m = Mask.bounds m' := by
  rw [bounds_eq, bounds_eq]
  try unfold classesIn
  rw [List.filter_congr fun i hi => h i (List.mem_range.mp hi)]

theorem testBit_foldl_or (l : List Nat) (m j : Nat) :
    (l.foldl (fun m i => m ||| 2 ^ i) m).testBit j = (m.testBit j || decide (j ∈ l)) := by
  induction l generalizing m with
  | nil => simp
  | cons i l ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Nat.testBit_two_pow]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]

theorem testBit_setMask (f : Nat → Bool) {i : Nat} (hi : i < HandClass.all.size) :
    (setMask f).testBit i = f i := by
  rw [setMask, testBit_foldl_or]
  simp only [Nat.zero_testBit, Bool.false_or, List.mem_filter, List.mem_range, hi, true_and, Bool.decide_eq_true]

theorem holds_hcpCap (x : Int) (c : HandClass) :
    (Constraint.ofTerm { bounds := [⟨.hcp, { max := some x }⟩] }).holds c = decide ((c.hcp : Int) ≤ x) := by
  simp [Constraint.holds, Constraint.ofTerm, Term.holds, Bound.holds, Range.contains, Metric.measure]
  rfl

theorem holds_partnerCap (s : State) : s.partnerCap.holds = fun c =>
    decide ((c.hcp : Int) ≤ Strength.deckHcp - floor s [s.seat, s.seat.lho, s.seat.rho] .hcp) := by
  funext c
  rw [State.partnerCap, shownFloor_eq, holds_hcpCap]

/-- Mask `m` capped by `k`, all of `m` where that leaves none, read bit by bit:
`k` holds of bit `j` where `q j`, which is never at `n` or above. -/
theorem testBit_capped (m k n i : Nat) (q : Nat → Bool) (hk : ∀ j, k.testBit j = q j)
    (hq : ∀ j, n ≤ j → q j = false) (hi : i < n) :
    (if m &&& k == 0 then m else m &&& k).testBit i =
      if (List.range n).any (fun j => m.testBit j && q j) then (m.testBit i && q i)
      else (m.testBit i && decide (i < n)) := by
  have hz : (m &&& k == 0) = !(List.range n).any (fun j => m.testBit j && q j) := by
    cases hb : (List.range n).any (fun j => m.testBit j && q j) with
    | true =>
      obtain ⟨j, -, hj⟩ := List.any_eq_true.mp hb
      simp only [Bool.not_true, beq_eq_false_iff_ne, ne_eq]
      intro h0
      have := congrArg (·.testBit j) h0
      simp only [Nat.testBit_and, hk, Nat.zero_testBit] at this
      rw [this] at hj
      exact Bool.false_ne_true hj
    | false =>
      simp only [Bool.not_false, beq_iff_eq]
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and, hk, Nat.zero_testBit]
      by_cases hj : j < n
      · simpa using List.any_eq_false.mp hb j (List.mem_range.mpr hj)
      · rw [hq j (Nat.le_of_not_lt hj), Bool.and_false]
  rw [apply_ite (Nat.testBit · i), hz]
  cases (List.range n).any (fun j => m.testBit j && q j) <;> simp [Nat.testBit_and, hk, hi]

theorem partnerMask_testBit (s : State) {i : Nat} (hi : i < HandClass.all.size) :
    s.partnerMask.testBit i = partnerHolds s i := by
  unfold State.partnerMask partnerHolds
  exact testBit_capped _ _ _ _ _
    (fun j => by rw [Constraint.fastMask_eq, Constraint.testBit_mask, getD_map_false, holds_partnerCap])
    (fun j hj => by rw [Array.getElem?_eq_none hj]; rfl) hi

theorem partnerBounds_eq (s : State) : s.partnerBounds = partnerBounds s := by
  unfold State.partnerBounds partnerBounds
  rw [bounds_congr (m' := setMask (partnerHolds s)) fun i hi => by
    rw [partnerMask_testBit s hi, testBit_setMask _ hi], bounds_eq_boundsOf]

/-! ## The calls offered -/

theorem get_pure {α : Type} (a : α) : (Thunk.pure a).get = a := rfl

theorem resolve_congr (n : Needs) {p q : Thunk Bounds} (h : p.get = q.get) : n.resolve p = n.resolve q := by
  induction n with
  | plain c => rfl
  | total t want => simp only [Needs.resolve, h]
  | and a b iha ihb => simp only [Needs.resolve, iha, ihb]
  | or a b iha ihb => simp only [Needs.resolve, iha, ihb]

/-- Masks `m` and `h` share a bit exactly where some bit below `n` is set in
both, `m` having none at `n` or above. -/
theorem and_bne_zero (m h n : Nat) (hm : ∀ j, n ≤ j → m.testBit j = false) :
    (m &&& h != 0) = (List.range n).any fun j => h.testBit j && m.testBit j := by
  cases hb : (List.range n).any (fun j => h.testBit j && m.testBit j) with
  | true =>
    obtain ⟨j, -, hj⟩ := List.any_eq_true.mp hb
    rw [bne_iff_ne, ne_eq]
    intro h0
    have := congrArg (·.testBit j) h0
    simp only [Nat.testBit_and, Nat.zero_testBit] at this
    rw [Bool.and_comm, this] at hj
    exact Bool.false_ne_true hj
  | false =>
    rw [bne_eq_false_iff_eq]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hj : j < n
    · have := List.any_eq_false.mp hb j (List.mem_range.mpr hj)
      rw [Bool.and_comm]; simpa using this
    · rw [hm j (Nat.le_of_not_lt hj), Bool.false_and]

theorem testBit_fastMask_ge (k : Constraint) {j : Nat} (hj : HandClass.all.size ≤ j) :
    k.fastMask.testBit j = false := by
  rw [Constraint.fastMask_eq, Constraint.testBit_mask, Array.getElem?_eq_none hj]
  rfl

/-- Some class the seat can be dealt meets `k` exactly where the mask of `k`
meets `s.dealable`. -/
theorem meets_dealable (s : State) (k : Constraint) :
    (k.fastMask &&& s.dealable != 0) =
      (List.range HandClass.all.size).any fun i => dealable s i && (HandClass.all[i]?.map k.holds).getD false := by
  rw [and_bne_zero _ _ _ fun j hj => testBit_fastMask_ge k hj]
  congr 1
  funext i
  rw [dealable_eq, Constraint.fastMask_eq, Constraint.testBit_mask]

/-- One rule's step in `Core` adds what the spec's tier adds for it. -/
theorem offerStep_fst (s : State) (partner : Thunk Bounds) (hp : partner.get = partnerBounds s) (tier : Nat)
    (taken : List Call) (acc : Offers) (seen : Array Notice) (r : Rule) :
    (offerStep s partner s.dealable tier taken (acc, seen) r).1 =
      tierOffers s (partnerBounds s) (dealable s) tier taken [r] acc := by
  rw [offerStep, tierOffers, tierOffers]
  dsimp only
  rcases hc : r.call.at s with _ | c
  · rfl
  · dsimp only
    by_cases hg : (!(r.guard.eval s && s.legal c) || taken.contains c) = true
    · simp only [hg, ↓reduceIte, Bool.true_or]
    · have hg' : (!(r.guard.eval s && s.legal c) || taken.contains c) = false := by simpa using hg
      simp only [hg', Bool.false_or, ↓reduceIte, Bool.false_eq_true]
      rcases hf : (acc.offers ++ acc.catchAll.toList).find? (·.call == c) with _ | x
      · simp only [hf]
        have hany : ((acc.offers ++ acc.catchAll.toList).any (·.call == c)) = false := by
          rw [List.any_eq_false]; intro y hy; simpa using List.find?_eq_none.mp hf y hy
        simp only [hany, ↓reduceIte, Bool.false_eq_true]
        rcases hn : r.needs (s.sideFacts s.seat.side).fit with _ | n
        · simp only
        · simp only
          rw [resolve_congr n (q := Thunk.pure (partnerBounds s)) (by rw [hp, get_pure])]
          cases r.catchAll
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [← meets_dealable]
            generalize (n.resolve (Thunk.pure (partnerBounds s))).fastMask = m
            generalize s.dealable = d
            by_cases h0 : m = 0
            · subst h0
              simp only [Nat.zero_and, beq_self_eq_true, bne_self_eq_false, ↓reduceIte, Bool.false_eq_true, ↓reduceIte]
            · have h0' : (m == 0) = false := by simpa using h0
              simp only [h0', Bool.false_eq_true, ↓reduceIte]
              by_cases hd : m &&& d = 0
              · simp only [hd, beq_self_eq_true, bne_self_eq_false, ↓reduceIte, Bool.false_eq_true, ↓reduceIte]
              · have hd' : (m &&& d == 0) = false := by simpa using hd
                have hd'' : (m &&& d != 0) = true := by simpa using hd
                simp only [hd', hd'', Bool.false_eq_true, ↓reduceIte, ↓reduceIte]
          · simp only [↓reduceIte]
            split <;> rfl
      · have hany : ((acc.offers ++ acc.catchAll.toList).any (·.call == c)) = true :=
          List.any_eq_true.mpr ⟨x, List.mem_of_find?_eq_some hf, List.find?_some (p := fun (y : Offer) => y.call == c) hf⟩
        simp only [hf, hany, ↓reduceIte]

theorem tierOffers_cons (s : State) (partner : Bounds) (dealable : Nat → Bool) (tier : Nat) (taken : List Call)
    (r : Rule) (rs : List Rule) (acc : Offers) :
    tierOffers s partner dealable tier taken (r :: rs) acc =
      tierOffers s partner dealable tier taken rs (tierOffers s partner dealable tier taken [r] acc) := by
  simp only [tierOffers]

/-- A tier's rules, folded by `offerStep`, give the spec's tier. -/
theorem foldl_offerStep (s : State) (partner : Thunk Bounds) (hp : partner.get = partnerBounds s) (tier : Nat)
    (taken : List Call) (rules : List Rule) : ∀ (acc : Offers) (seen : Array Notice),
    (rules.foldl (offerStep s partner s.dealable tier taken) (acc, seen)).1 =
      tierOffers s (partnerBounds s) (dealable s) tier taken rules acc := by
  induction rules with
  | nil => intro acc seen; simp only [List.foldl_nil, tierOffers]
  | cons r rs ih =>
    intro acc seen
    rw [List.foldl_cons, tierOffers_cons, ← offerStep_fst s partner hp]
    exact ih _ _

theorem offerTierNoting_fst (s : State) (partner : Thunk Bounds) (hp : partner.get = partnerBounds s) (tier : Nat)
    (taken : List Call) (rules : List Rule) :
    (offerTierNoting s partner s.dealable tier taken rules).1 =
      tierOffers s (partnerBounds s) (dealable s) tier taken rules {} :=
  foldl_offerStep s partner hp tier taken rules {} #[]

/-- The tiers, folded by `offersStep`, give the spec's offers, the calls they
take and the tier's number. -/
theorem foldl_tierStep (s : State) (partner : Thunk Bounds) (hp : partner.get = partnerBounds s)
    (ts : List Situation) : ∀ (acc : Offers) (taken : List Call) (tier : Nat) (seen : Array Notice),
    let r := ts.foldl (offersStep s s.dealable partner) (acc, taken, tier, seen)
    (r.1, r.2.1, r.2.2.1) = ts.foldl (addTier s) (acc, taken, tier) := by
  induction ts with
  | nil => intro acc taken tier seen; rfl
  | cons x xs ih =>
    intro acc taken tier seen
    rw [List.foldl_cons, List.foldl_cons, offersStep]
    have ho := offerTierNoting_fst s partner hp tier taken x.rules
    generalize offerTierNoting s partner s.dealable tier taken x.rules = r at ho
    obtain ⟨o, more⟩ := r
    simp only at ho
    rw [addTier]
    simp only [ho]
    exact ih _ _ _ _

theorem get_mk {α : Type} (f : Unit → α) : (Thunk.mk f).get = f () := rfl

/-- `Core`'s offers at a state are the spec's. -/
theorem offersAt_eq (sys : System) (s : State) : sys.offersAt s = offers sys s := by
  unfold System.offersAt System.offersWith System.offersOf System.offersNoting offers State.holdable
  have hp : (Thunk.mk fun _ => s.partnerBounds).get = partnerBounds s := by rw [get_mk, partnerBounds_eq]
  have h := foldl_tierStep s _ hp (sys.tiers s) {} [] 0 #[]
  generalize (sys.tiers s).foldl (offersStep s s.dealable (Thunk.mk fun _ => s.partnerBounds)) ({}, [], 0, #[]) = r at h
  obtain ⟨out, taken, tier, seen⟩ := r
  simp only at h
  dsimp only
  rw [← h]

/-! ## The state after each call -/

theorem testBit_setMask_ge (f : Nat → Bool) {i : Nat} (hi : HandClass.all.size ≤ i) :
    (setMask f).testBit i = false := by
  rw [setMask, testBit_foldl_or]
  simp only [Nat.zero_testBit, Bool.false_or, List.mem_filter, List.mem_range, decide_eq_false_iff_not, not_and]
  intro h; omega

/-- The hands each call shows, as `Core` works them out, are the spec's. -/
theorem shownBy_offersAt (sys : System) (s : State) (call : Call) :
    shownBy (sys.offersAt s) s.dealable s.dealable call = shows sys s call := by
  rw [shownBy_eq, shows]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_shownIn]
  by_cases hi : i < HandClass.all.size
  · rw [testBit_setMask _ hi, dealable_eq, offersAt_eq]
    simp [hi]
  · rw [testBit_setMask_ge _ (Nat.le_of_not_lt hi)]
    simp [hi]

/-- `Core`'s state after a call is the spec's. -/
theorem advance_eq (sys : System) (s : State) (call : Call) : sys.advance s call = advance sys s call := by
  unfold System.advance advance
  split
  · rfl
  · dsimp only
    have ho : sys.offersWith s s.holdable = offers sys s := offersAt_eq sys s
    have hs : shownBy (sys.offersWith s s.holdable) s.holdable s.holdable = shows sys s := by
      funext call
      exact shownBy_offersAt sys s call
    rw [hs, ho]

/-- `Core`'s state after an auction is the spec's. -/
theorem replay_eq (sys : System) (calls : List Call) : sys.replay calls = replay sys calls := by
  unfold System.replay replay
  have : sys.advance = advance sys := by
    funext s call
    exact advance_eq sys s call
  rw [this]

/-! ## The call a hand makes -/

/-- The call the spec makes with a hand is the call of `Core`'s offer for its
class and placement. -/
theorem bid_eq (sys : System) (calls : List Call) (h : Hand) :
    bid sys calls h = (sys.bidAfter calls h.toClass (placement h)).map (·.call) := by
  rw [bid, System.bidAfter, replay_eq, offersAt_eq]

end Bid.Spec
