import Bid.Build.NodeLemmas
import Bid.Spec.Hands.PlacementLemmas
import Bid.Spec.Checked

/-!
# A passing check, in the spec's terms

In: a system, and expansions each of a position in the slot asked for
(`FetchOk`), as the pool gives. Out: `CheckSound`, the statement that a walk
reporting no error has the properties of `Bid/Spec/Checked.lean`: every hand
gets a call wherever a `cover` set applies (`Spec.Covers`), and no hand fits
two offers neither beats (`Spec.Unambiguous`); and `check_sound`, its proof.

- `reaches_walked`: every state the spec reaches that has tiers is the root's
  or one the walk goes to (`Walked`). A call some hand the seat can be dealt
  shows is an item there (`item_of_expansion`), and the walk's next state is
  the spec's (`next_eq_advance`).
- `no_error_at`: the checks there report no error (`walkWith_reports`).
- `covers_of` and `unambiguous_of`: so `cover` and the overlaps check pass
  there (`check_error`), which is what `Spec.Covers` and `Spec.Unambiguous`
  ask of the position.
-/

namespace Bid.Build

/-- A walk that reports no error is of a system that covers and is
unambiguous. -/
def CheckSound : Prop :=
  ∀ (sys : System) (f : Pos → Id Expansion), sys.noNames = true → FetchOk f sys →
    (∀ d ∈ (walkWith f sys).graph.diagnostics, d.level ≠ .error) →
    Spec.Covers sys ∧ Spec.Unambiguous sys

variable (sys : System)

/-! ## The states the spec reaches -/

theorem tiers_ne_nil {s : State} (h : sys.tiers s ≠ []) : s.finished = false ∧ s.depth < sys.maxDepth := by
  unfold System.tiers System.tiersBy at h
  split at h
  · exact absurd rfl h
  · rename_i hc
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at hc
    exact ⟨hc.1, by omega⟩

theorem tiers_length (s : State) : (sys.tiers s).length ≤ 2 := by
  unfold System.tiers System.tiersBy
  split
  · simp
  · split
    · simp
    · split
      · split <;> cases sys.mostSpecific s true <;> simp
      · cases sys.mostSpecific s true <;> simp

theorem offers_nil {s : State} (h : sys.tiers s = []) :
    (Spec.offers sys s).offers = [] ∧ (Spec.offers sys s).catchAll = none := by
  simp [Spec.offers, h]

/-- A class shows a call only where an offer, or the catch-all, makes it. -/
theorem offered_of_shows {s : State} {c : Call} {i : Nat} (h : (Spec.shows sys s c).testBit i = true) :
    ∃ x, (x ∈ (Spec.offers sys s).offers ∨ (Spec.offers sys s).catchAll = some x) ∧ x.call = c := by
  have hi : i < HandClass.all.size := by
    refine Nat.lt_of_not_le fun hi => ?_
    rw [Spec.shows, Spec.testBit_setMask_ge _ hi] at h
    cases h
  rw [Spec.shows, Spec.testBit_setMask _ hi] at h
  have hp : ∃ p x, System.pick (Spec.offers sys s) (Spec.dealable s i) i p = some x ∧ x.call = c := by
    unfold System.showsAt at h
    split at h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨-, h⟩ := h
      split at h
      · obtain ⟨p, -, hp⟩ := List.any_eq_true.mp h
        cases hx : System.pick (Spec.offers sys s) (Spec.dealable s i) i p with
        | none => rw [hx] at hp; cases hp
        | some x => rw [hx] at hp; exact ⟨p, x, hx, by simpa using hp⟩
      · cases h
    · cases hx : System.pick (Spec.offers sys s) (Spec.dealable s i) i default with
      | none => rw [hx] at h; cases h
      | some x => rw [hx] at h; exact ⟨default, x, hx, by simpa using h⟩
  obtain ⟨p, x, hx, rfl⟩ := hp
  refine ⟨x, ?_, rfl⟩
  unfold System.pick at hx
  cases hc : HandClass.all[i]? with
  | none => rw [hc] at hx; cases hx
  | some cl =>
    rw [hc] at hx
    simp only [Option.bind_some, System.pickClass] at hx
    cases hb : best (·.needs.holdsAt cl p) Offer.beats (Spec.offers sys s).offers with
    | some a =>
      rw [hb] at hx
      simp only [Option.some_or, Option.some.injEq] at hx
      subst hx
      exact .inl (best_some Offer.beats_irrefl Offer.beats_trans hb).1
    | none =>
      rw [hb, Option.none_or] at hx
      exact .inr (Option.filter_eq_some_iff.mp hx).1

/-- The offers at a position as the walk makes them are `Core`'s there. -/
theorem expansion_offers {r : Pos} (hr : Proper sys r) : (expansion r.state r.tiers).offers = sys.offersAt r.state := by
  show (System.offersNoting r.state r.tiers r.state.dealable (Thunk.mk fun _ => r.state.partnerBounds)).1 = _
  rw [hr.2.1]
  rfl

theorem advanceIn_congr (o : Offers) (g g' : Call → Nat) (s : State) (c : Call) (h : g c = g' c) :
    System.advanceIn o g s c = System.advanceIn o g' s c := by
  unfold System.advanceIn
  rw [h]

/-- The state the walk goes to after an item is the spec's after its call,
but for a pass before anyone opened. -/
theorem next_eq_advance {r : Pos} (hr : Proper sys r) {it : Item} (hit : it ∈ (expansion r.state r.tiers).items)
    (hside : r.state.standing.isSome = true ∨ it.offer.call ≠ .pass) :
    (expansion r.state r.tiers).next r.state it = Spec.advance sys r.state it.offer.call := by
  have hsh : it.shown = Spec.shows sys r.state it.offer.call := by
    rw [shown_of_mem hit, expansion_offers sys hr, Spec.shownBy_offersAt]
  unfold Expansion.next Spec.advance
  have hc : ¬ (it.offer.call == .pass && r.state.standing.isNone) = true := by
    intro h
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
    rcases hside with hs | hs
    · rw [h.2] at hs; cases hs
    · exact hs h.1
  rw [ite_eq_right_of_eq_false _ _ (eq_false hc), expansion_offers sys hr, Spec.offersAt_eq, hsh]
  exact advanceIn_congr _ _ _ _ _ rfl

theorem standing_step {s : State} {c : Call} (e : Effects) (hl : s.legal c = true)
    (hside : s.standing.isSome = true ∨ c ≠ .pass) : (s.step c e).standing.isSome = true := by
  cases c with
  | bid b => rfl
  | pass =>
    rcases hside with h | h
    · exact h
    · exact absurd rfl h
  | double =>
    show s.standing.isSome = true
    cases hs : s.standing with
    | some _ => rfl
    | none => simp [State.legal, hs] at hl
  | redouble =>
    show s.standing.isSome = true
    cases hs : s.standing with
    | some _ => rfl
    | none => simp [State.legal, hs] at hl

/-- Every state the spec reaches that has tiers is the root's or one the walk
goes to. -/
theorem reaches_walked {s : State} (h : Spec.Reaches sys s) (ht : sys.tiers s ≠ []) :
    ∃ q, (q = rootPos sys ∨ Walked sys q) ∧ q.state = s := by
  induction h with
  | start => exact ⟨rootPos sys, .inl rfl, rfl⟩
  | @step s c _ hside hwit ih =>
    obtain ⟨i, hdi, hsi⟩ := hwit
    obtain ⟨x, hx, hxc⟩ := offered_of_shows sys hsi
    have hts : sys.tiers s ≠ [] := by
      intro he
      obtain ⟨h1, h2⟩ := offers_nil sys he
      rcases hx with hx | hx
      · rw [h1] at hx; cases hx
      · rw [h2] at hx; cases hx
    obtain ⟨q, hq, rfl⟩ := ih hts
    have hp : Proper sys q := by
      rcases hq with rfl | hq
      · exact proper_root sys
      · exact hq.proper sys
    have ho : (expansion q.state q.tiers).offers = Spec.offers sys q.state := by
      rw [expansion_offers sys hp, Spec.offersAt_eq]
    have hs : (System.shownBy (expansion q.state q.tiers).offers q.state.dealable x.call &&& q.state.dealable == 0)
        = false := by
      rw [expansion_offers sys hp, Spec.shownBy_offersAt, hxc]
      have hb : (Spec.shows sys q.state c &&& q.state.dealable).testBit i = true := by
        rw [Nat.testBit_and, hsi, Spec.dealable_eq, hdi]; rfl
      cases h0 : (Spec.shows sys q.state c &&& q.state.dealable == 0)
      · rfl
      · rw [beq_iff_eq] at h0; rw [h0, Nat.zero_testBit] at hb; cases hb
    obtain ⟨it, hit, hix⟩ := item_of_expansion (by rw [ho]; exact hx) hs
    have hcall : it.offer.call = c := by rw [hix, hxc]
    have hnext := next_eq_advance sys hp hit (by rw [hcall]; exact hside)
    rw [hcall] at hnext
    obtain ⟨hfin, hdep⟩ := tiers_ne_nil sys ht
    have hst : (Spec.advance sys q.state c).standing.isSome = true := by
      obtain ⟨e, he⟩ := next_step (expansion q.state q.tiers) q.state it
      rw [← hnext, he]
      exact standing_step e (items_legal _ _ hit) (by rw [hcall]; exact hside)
    let s' := Spec.advance sys q.state c
    let q' : Pos := ⟨s', sys.tiersIn (Dispatch.of sys.situations) s',
      (key s', situationKey (sys.tiersIn (Dispatch.of sys.situations) s'))⟩
    have hsucc : Succ sys q q' := by
      refine ⟨it, hit, ?_⟩
      rw [hnext]
      unfold Next.ofPure
      have h1 : ¬ (s'.finished || (s'.standing.isNone && decide (s'.depth > 0))) = true := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none, not_or, not_and]
        refine ⟨by simp [s', hfin], fun h => ?_⟩
        simp [s', h] at hst
      have h2 : ¬ s'.depth ≥ sys.maxDepth := by simp only [s']; omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]
    refine ⟨q', .inr ?_, rfl⟩
    rcases hq with rfl | hq
    · exact .root hsucc
    · exact .step hq hsucc

/-! ## The checks at each position -/

theorem Level.eq_error {l : Level} (h : l.name = Level.error.name) : l = .error := by
  cases l
  · rfl
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem checked_eq (s : State) (ts : List Situation) :
    ∃ n, (expansion s ts).checked = check s.dealable ts (expansion s ts).offers n := by
  unfold expansion
  dsimp only
  generalize System.offersNoting s ts s.dealable (Thunk.mk fun _ => s.partnerBounds) = pr
  obtain ⟨o, n⟩ := pr
  exact ⟨n, rfl⟩

/-- Where the walk reports no error, neither do the checks at a state the spec
reaches that has tiers. -/
theorem no_error_at {f : Pos → Id Expansion} (hn : sys.noNames = true) (hf : FetchOk f sys)
    (hok : ∀ d ∈ (walkWith f sys).graph.diagnostics, d.level ≠ .error) {s : State} (h : Spec.Reaches sys s)
    (ht : sys.tiers s ≠ []) :
    ∃ n, ∀ dg ∈ (check s.dealable (sys.tiers s) (Spec.offers sys s) n).diagnostics, dg.level ≠ .error := by
  obtain ⟨q, hq, rfl⟩ := reaches_walked sys h ht
  have hp : Proper sys q := by
    rcases hq with rfl | hq
    · exact proper_root sys
    · exact hq.proper sys
  obtain ⟨n, hc⟩ := checked_eq q.state q.tiers
  refine ⟨n, fun dg hdg he => ?_⟩
  rw [← hp.2.1, ← Spec.offersAt_eq, ← expansion_offers sys hp, ← hc] at hdg
  obtain ⟨d, hd, hk⟩ := walkWith_reports f sys hn hf hq dg hdg
  have hl : d.level.name = Level.error.name := by
    have := congrArg Prod.fst hk
    simp only [dkey] at this
    rw [this, he]
  exact hok d hd (Level.eq_error hl)

/-! ## Cover and overlaps, in the spec's terms -/

/-- Where checks with a `cover` situation report no error, every hand the
seat can be dealt, within the domain, gets a call. -/
theorem covers_of {s : State} {n : Array System.Notice}
    (hok : ∀ dg ∈ (check s.dealable (sys.tiers s) (Spec.offers sys s) n).diagnostics, dg.level ≠ .error)
    (hcov : (sys.tiers s).any (·.cover) = true) (h : Hand) (i : Nat) (hc : HandClass.all[i]? = some h.toClass)
    (hd : Spec.dealable s i = true) (hdom : (Spec.offers sys s).domain.holds h.toClass = true) :
    (System.pickAny (Spec.offers sys s) h.toClass (Spec.placement h)).isSome = true := by
  have hne : sys.tiers s ≠ [] := by intro he; rw [he] at hcov; cases hcov
  cases hpk : System.pickAny (Spec.offers sys s) h.toClass (Spec.placement h) with
  | some _ => rfl
  | none =>
    exfalso
    unfold System.pickAny at hpk
    rw [Option.or_eq_none_iff] at hpk
    obtain ⟨hb, hca⟩ := hpk
    have hpick : System.pick (Spec.offers sys s) true i (Spec.placement h) = none := by
      simp [System.pick, hc, System.pickClass, hb, hca]
    have hgap : (coverGap s.dealable (Spec.offers sys s) != 0) = true :=
      (coverGap_ne_zero _ _).mpr ⟨hca, i, h.toClass, Spec.placement h, hc, Spec.placement_mem h,
        by rw [Spec.dealable_eq]; exact hd, hdom, hpick⟩
    have hfind : ∃ c, ((sys.tiers s).take 2).find? (·.cover) = some c := by
      rw [List.take_of_length_le (tiers_length sys s)]
      obtain ⟨x, hx, hxc⟩ := List.any_eq_true.mp hcov
      cases hf : (sys.tiers s).find? (·.cover) with
      | some c => exact ⟨c, rfl⟩
      | none => exact absurd hxc (by simpa using List.find?_eq_none.mp hf x hx)
    obtain ⟨dg, hdg, hl⟩ := check_error hne _ n (.inl ⟨hgap, hfind⟩)
    exact hok dg hdg hl

/-- Where the checks report no error, no hand the seat can be dealt fits two
offers of one tier and one priority with different calls. -/
theorem unambiguous_of {s : State} {n : Array System.Notice}
    (hok : ∀ dg ∈ (check s.dealable (sys.tiers s) (Spec.offers sys s) n).diagnostics, dg.level ≠ .error)
    (hne : sys.tiers s ≠ []) {a b : Offer} (ha : a ∈ (Spec.offers sys s).offers) (hb : b ∈ (Spec.offers sys s).offers)
    (ht : a.tier = b.tier) (hpr : a.rule.priority = b.rule.priority) (h : Hand) (i : Nat)
    (hc : HandClass.all[i]? = some h.toClass) (hd : Spec.dealable s i = true)
    (hah : a.needs.holdsAt h.toClass (Spec.placement h) = true)
    (hbh : b.needs.holdsAt h.toClass (Spec.placement h) = true) : a.call = b.call := by
  refine Classical.byContradiction fun hcall => ?_
  let o := Spec.offers sys s
  obtain ⟨sb, j, hslot⟩ := hand_slot s.dealable o hc (Spec.placement_mem h) (by rw [Spec.dealable_eq]; exact hd)
  obtain ⟨ka, hka⟩ := List.mem_iff_getElem?.mp ha
  obtain ⟨kb, hkb⟩ := List.mem_iff_getElem?.mp hb
  have hk : ka ≠ kb := by
    intro he; rw [he, hkb] at hka; cases hka; exact hcall rfl
  -- the pair, first the lower index
  have pair : ∀ {x y : Offer} {kx ky : Nat}, o.offers[kx]? = some x → o.offers[ky]? = some y → kx < ky →
      x ∈ o.offers → y ∈ o.offers → x.tier = y.tier → x.rule.priority = y.rule.priority →
      x.needs.holdsAt h.toClass (Spec.placement h) = true → y.needs.holdsAt h.toClass (Spec.placement h) = true →
      False := by
    intro x y kx ky hx hy hlt hxm hym hxt hxp hxh hyh
    let mx := Match.mk x (x.rule.priority - tierStep * x.tier) ((universeOf s.dealable o).mask x.needs)
    let my := Match.mk y (y.rule.priority - tierStep * y.tier) ((universeOf s.dealable o).mask y.needs)
    have hmem : (kx, ky, mx.hands &&& my.hands) ∈ overlaps (matchesOf s.dealable (sys.tiers s) o) := by
      refine (mem_overlaps _ _ _ _).mpr ⟨hlt, mx, my, matchesOf_getElem? _ _ _ hx, matchesOf_getElem? _ _ _ hy,
        by simp only [mx, my, hxt, hxp], rfl, ?_⟩
      refine (Hands.ne_zero_iff _).mpr ⟨sb, j, ?_⟩
      simp only [mx, my, Hands.has_and, hslot x hxm, hslot y hym, hxh, hyh, Bool.and_self]
    obtain ⟨dg, hdg, hl⟩ := check_error hne o n (.inr ⟨_, hmem⟩)
    exact hok dg hdg hl
  rcases Nat.lt_or_gt_of_ne hk with hlt | hlt
  · exact pair hka hkb hlt ha hb ht hpr hah hbh
  · exact pair hkb hka hlt hb ha ht.symm hpr.symm hbh hah

/-- A walk that reports no error is of a system that covers and is
unambiguous. -/
theorem check_sound : CheckSound := by
  intro sys f hn hf hok
  constructor
  · intro s hs hcov h i hc hd hdom
    have hne : sys.tiers s ≠ [] := by intro he; rw [he] at hcov; cases hcov
    obtain ⟨n, hn'⟩ := no_error_at sys hn hf hok hs hne
    exact covers_of sys hn' hcov h i hc hd hdom
  · intro s hs a ha b hb ht hpr h i hc hd hah hbh
    have hne : sys.tiers s ≠ [] := by
      intro he; rw [(offers_nil sys he).1] at ha; cases ha
    obtain ⟨n, hn'⟩ := no_error_at sys hn hf hok hs hne
    exact unambiguous_of sys hn' hne ha hb ht hpr h i hc hd hah hbh

end Bid.Build
