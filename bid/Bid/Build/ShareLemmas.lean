import Bid.Build.Graph
import Bid.Build.CheckLemmas
import Bid.Spec.Language.Reach

/-!
Sharing proved: the walk may work out a position once per key
(`Bid.Build.key`) and situation.

- `agree_of_key`: two reached positions (`State.Reach`) with one key are alike
  (`State.Agree`): they differ at most in their last two actions and the order
  of their flags. `key_of_agree`: alike positions have one key.
- `tiers_agree`, `expansion_agree`: alike positions are in the same situations
  and expand alike, where no guard of the system has a literal list of names
  (`System.noNames`).
- `items_legal`: every call the walk follows is legal, so the positions after
  it are reached.
- `share`: two reached positions with one key are in the same situations,
  expand alike, and each call the walk follows leads from both to reached
  positions with one key again.
-/
namespace Bid.Build
open State

theorem steps_inj {a b c : Seat} (h : steps a b = steps a c) : b = c := by
  revert h; cases a <;> cases b <;> cases c <;> decide

theorem nonEmpty_inj {t t' : String} (h : nonEmpty t = nonEmpty t') : t = t' := by
  unfold nonEmpty at h
  split at h <;> split at h <;> simp_all [String.isEmpty_iff]

theorem tag_of_nonEmpty (t : String) : (nonEmpty t).getD "" = t := by
  unfold nonEmpty; split <;> simp_all [String.isEmpty_iff]

theorem sum_rot (f : Seat → Nat) (a : Seat) :
    ((List.range 4).map fun i => f (a.after i)).sum = (Seat.all.map f).sum := by
  cases a <;> simp [Seat.all, Seat.after, Seat.ofOrder, Seat.order, List.range_succ] <;> omega

theorem key_seats {s s' : State} (hk : key s = key s') :
    (List.range 4).map (fun i => seatKey s (s.seat.after i)) = (List.range 4).map (fun i => seatKey s' (s'.seat.after i)) := by
  have := congrArg Key.seats hk; exact this

/-- Reached states with one key have one seat to call. -/
theorem seat_of_key {s s' : State} (h : Inv s) (h' : Inv s') (hk : key s = key s') : s.seat = s'.seat := by
  have hc := congrArg (List.map SeatKey.calls) (key_seats hk)
  simp only [List.map_map] at hc
  have hsum := congrArg List.sum hc
  have e1 := sum_rot (fun x => (s.facts x).calls) s.seat
  have e2 := sum_rot (fun x => (s'.facts x).calls) s'.seat
  simp only [Function.comp_def, seatKey] at hsum e1 e2
  have hd : s.depth = s'.depth := by rw [h.depthCalls, h'.depthCalls, ← e1, ← e2, hsum]
  rw [h.seatDepth, h'.seatDepth, hd]

theorem seatKey_eq {s s' : State} (h : Inv s) (h' : Inv s') (hk : key s = key s') (x : Seat) :
    seatKey s x = seatKey s' x := by
  have hseat := seat_of_key h h' hk
  have hl := key_seats hk
  rw [← hseat] at hl
  have hx : ∃ i < 4, s.seat.after i = x := by
    refine ⟨steps s.seat x, ?_, ?_⟩ <;> cases hs : s.seat <;> cases x <;> decide
  obtain ⟨i, hi, rfl⟩ := hx
  have := congrArg (·[i]?) hl
  simpa [List.getElem?_map, List.getElem?_range hi] using this

theorem lastBid_of_key {f f' : SeatFacts} (h1 : f.lastBid.map (·.1) = f'.lastBid.map (·.1))
    (h2 : f.lastBid.bind (nonEmpty ·.2) = f'.lastBid.bind (nonEmpty ·.2)) : f.lastBid = f'.lastBid := by
  rcases hb : f.lastBid with _ | ⟨b, t⟩ <;> rcases hb' : f'.lastBid with _ | ⟨b', t'⟩ <;>
    simp only [hb, hb', Option.map_none, Option.map_some, Option.bind_none, Option.bind_some, Option.some.injEq,
      reduceCtorEq] at h1 h2 ⊢
  rw [h1, nonEmpty_inj h2]

theorem callKind_inj {c c' : Call} (h : callKindIndex c = callKindIndex c') (hb : ∀ b b', c = .bid b → c' = .bid b' → b = b') :
    c = c' := by
  cases c <;> cases c' <;> simp_all [callKindIndex]

theorem facts_of_key {s s' : State} (h : Inv s) (h' : Inv s') (hk : key s = key s') (x : Seat) :
    s.facts x = s'.facts x := by
  have hkx := fun y => seatKey_eq h h' hk y
  have hlb : ∀ y, (s.facts y).lastBid = (s'.facts y).lastBid := fun y => by
    have := hkx y; simp only [seatKey, SeatKey.mk.injEq] at this
    exact lastBid_of_key this.2.2.2.2.2.2.2.2.1 this.2.2.2.2.2.2.2.2.2.2
  have hlc : ∀ y, (s.facts y).lastCall = (s'.facts y).lastCall := fun y => by
    have := hkx y; simp only [seatKey, SeatKey.mk.injEq] at this
    have hk' := this.2.2.2.2.2.2.2.2.2.1
    rcases hc : (s.facts y).lastCall with _ | c <;> rcases hc' : (s'.facts y).lastCall with _ | c' <;>
      simp only [hc, hc', Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at hk' ⊢
    · rw [callKind_inj hk' fun b b' e e' => by
        have h1 := h.lastCallBid y b (by rw [hc, e])
        have h2 := h'.lastCallBid y b' (by rw [hc', e'])
        rw [hlb y] at h1; rw [h1] at h2; simpa using h2]
  have hk2 := hkx x
  simp only [seatKey, SeatKey.mk.injEq] at hk2
  obtain ⟨hcalls, hcomp, hpa, hpb, hpbc, hrd, hso, hspe, -, -, -⟩ := hk2
  have hspe' : (s.facts x).sincePartnerEntered = (s'.facts x).sincePartnerEntered := by
    cases ha : (s.facts x).sincePartnerEntered with
    | none =>
      cases hb : (s'.facts x).sincePartnerEntered with
      | none => rfl
      | some n' =>
        rw [ha, hb] at hspe; simp only [Option.getD_none, Option.getD_some] at hspe; subst hspe
        exfalso
        have e1 := h.speNone x ha
        have e2 := (h'.spe0 x hb).1
        rw [← hlc] at e2
        cases hp : (s.facts x.partner).lastCall <;> rw [hp] at e1 e2 <;> simp_all
    | some n =>
      cases hb : (s'.facts x).sincePartnerEntered with
      | none =>
        rw [ha, hb] at hspe; simp only [Option.getD_none, Option.getD_some] at hspe; subst hspe
        exfalso
        have e1 := h'.speNone x hb
        have e2 := (h.spe0 x ha).1
        rw [hlc] at e2
        cases hp : (s'.facts x.partner).lastCall <;> rw [hp] at e1 e2 <;> simp_all
      | some n' =>
        rw [ha, hb] at hspe; simp only [Option.getD_some] at hspe; rw [hspe]
  have hact : (s.facts x).acted = (s'.facts x).acted := by
    rw [h.acted, h'.acted, hlb, hcomp]
  have hshown : (s.facts x).shown = (s'.facts x).shown := by
    have := congrArg (List.map MaskKey.mask) (congrArg Key.shown hk)
    have hseat := seat_of_key h h' hk
    simp only [key, List.map_map, Function.comp_def, MaskKey.of] at this
    rw [← hseat] at this
    have hx : ∃ i < 4, s.seat.after i = x := by
      refine ⟨steps s.seat x, ?_, ?_⟩ <;> cases hs : s.seat <;> cases x <;> decide
    obtain ⟨i, hi, rfl⟩ := hx
    have := congrArg (·[i]?) this
    simpa [List.getElem?_map, List.getElem?_range hi] using this
  have hlbx := hlb x
  have hlcx := hlc x
  clear hlb hlc hkx
  generalize s.facts x = f at *
  generalize s'.facts x = f' at *
  cases f; cases f'
  simp_all

theorem map_steps_inj {a : Seat} {o o' : Option Seat} (h : o.map (steps a ·) = o'.map (steps a ·)) : o = o' := by
  cases o <;> cases o' <;> simp_all
  exact steps_inj h

theorem sideFacts_of_key {s s' : State} (h : Inv s) (h' : Inv s') (hk : key s = key s') (t : Side) :
    s.sideFacts t = s'.sideFacts t := by
  have hseat := seat_of_key h h' hk
  have hside : ∀ t, sideKey s t = sideKey s' t → s.sideFacts t = s'.sideFacts t := by
    intro t ht
    simp only [sideKey, SideKey.mk.injEq] at ht
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ht
    rw [hseat] at h2
    have h2' := map_steps_inj h2
    generalize s.sideFacts t = f at *
    generalize s'.sideFacts t = f' at *
    cases f; cases f'; simp_all
  have ho : sideKey s s.seat.side = sideKey s' s'.seat.side := by have := congrArg Key.own hk; exact this
  have hx : sideKey s s.seat.side.other = sideKey s' s'.seat.side.other := by
    have := congrArg Key.other hk; exact this
  rw [← hseat] at ho hx
  by_cases ht : t = s.seat.side
  · subst ht; exact hside _ ho
  · rw [State.side_eq_other ht]; exact hside _ hx

theorem standing_of_key {s s' : State} (h : Inv s) (h' : Inv s') (hk : key s = key s') : s.standing = s'.standing := by
  have hseat := seat_of_key h h' hk
  have hst := congrArg Key.standing hk
  simp only [key] at hst
  rw [← hseat] at hst
  rcases ha : s.standing with _ | ⟨b, by_⟩ <;> rcases hb : s'.standing with _ | ⟨b', by'⟩ <;>
    simp only [ha, hb, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hst ⊢
  obtain ⟨rfl, -⟩ := hst
  refine ⟨rfl, ?_⟩
  obtain ⟨e1, e2, -⟩ := h.standingSome b by_ ha
  obtain ⟨e1', -⟩ := h'.standingSome b by' hb
  rw [← facts_of_key h h' hk] at e1'
  apply Classical.byContradiction; intro hne
  rcases hp : (s.facts by').lastBid with _ | p
  · rw [hp] at e1'; cases e1'
  · have := e2 by' (Ne.symm hne) p hp
    rw [hp] at e1'; simp at e1'; rw [e1'] at this; exact Nat.lt_irrefl _ this

theorem opening_of_key {s s' : State} (h : Inv s) (h' : Inv s') (hk : key s = key s') : s.opening = s'.opening := by
  have hseat := seat_of_key h h' hk
  have ho := congrArg Key.opening hk
  simp only [key] at ho
  rw [← hseat] at ho
  rcases ha : s.opening with _ | ⟨x, b, t⟩ <;> rcases hb : s'.opening with _ | ⟨x', b', t'⟩ <;>
    simp only [ha, hb, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at ho ⊢
  exact ⟨steps_inj ho.1, ho.2.1, nonEmpty_inj ho.2.2⟩

theorem flags_of_key {s s' : State} (hk : key s = key s') : s.flags.Perm s'.flags := by
  have hf := congrArg Key.flags hk
  simp only [key] at hf
  exact (List.mergeSort_perm s.flags _).symm.trans (by rw [hf]; exact List.mergeSort_perm s'.flags _)

theorem bySeat_ext {α : Type} {a b : BySeat α} (h : ∀ x, a.get x = b.get x) : a = b := by
  have := h .north; have := h .east; have := h .south; have := h .west
  cases a; cases b; simp_all [BySeat.get]

theorem bySide_ext {α : Type} {a b : BySide α} (h : ∀ x, a.get x = b.get x) : a = b := by
  have := h .northSouth; have := h .eastWest
  cases a; cases b; simp_all [BySide.get]

/-- Reached states with one key are alike: they differ at most in their last
actions and the order of their flags. -/
theorem agree_of_key {s s' : State} (h : Inv s) (h' : Inv s') (hk : key s = key s') : State.Agree s s' := by
  refine ⟨?_, flags_of_key hk⟩
  have hseat := seat_of_key h h' hk
  have hseats : s.seats = s'.seats := bySeat_ext (facts_of_key h h' hk)
  have hsides : s.sides = s'.sides := bySide_ext (sideFacts_of_key h h' hk)
  have hst := standing_of_key h h' hk
  have hop := opening_of_key h h' hk
  have hd : s.doubled = s'.doubled := by have := congrArg Key.doubled hk; exact this
  have htp : s.trailingPasses = s'.trailingPasses := by have := congrArg Key.trailingPasses hk; exact this
  have hdep : s.depth = s'.depth := by
    have e1 := h.seatDepth; have e2 := h'.seatDepth
    rw [h.depthCalls, h'.depthCalls]
    congr 1; apply List.map_congr_left; intro x _; rw [facts_of_key h h' hk]
  have hlp : s.leadingPasses = s'.leadingPasses := by rw [h.leading, h'.leading]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := s
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := s'
  simp_all [State.strip]

theorem sort_perm {l l' : List String} (h : l.Perm l') :
    (l.mergeSort fun a b => decide (a ≤ b)) = l'.mergeSort fun a b => decide (a ≤ b) := by
  have trans : ∀ a b c : String, decide (a ≤ b) = true → decide (b ≤ c) = true → decide (a ≤ c) = true := by
    intro a b c h1 h2; simp only [decide_eq_true_eq] at *; exact Std.le_trans h1 h2
  have total : ∀ a b : String, (decide (a ≤ b) || decide (b ≤ a)) = true := by
    intro a b; rcases Std.le_total (a := a) (b := b) with h | h <;> simp [h]
  apply List.Perm.eq_of_pairwise (le := fun a b => decide (a ≤ b))
  · intro a b _ _ h1 h2; simp only [decide_eq_true_eq] at h1 h2; exact Std.le_antisymm h1 h2
  · exact List.pairwise_mergeSort trans total _
  · exact List.pairwise_mergeSort trans total _
  · exact (List.mergeSort_perm _ _).trans (h.trans (List.mergeSort_perm _ _).symm)

/-- Alike states have one key. -/
theorem key_of_agree {s s' : State} (ha : State.Agree s s') : key s = key s' := by
  obtain ⟨hs, hp⟩ := ha
  have hsort := sort_perm hp
  obtain ⟨_, _, _, _, _, _, _, _, _, fl, _⟩ := s
  obtain ⟨_, _, _, _, _, _, _, _, _, fl', _⟩ := s'
  simp only [State.strip, State.mk.injEq] at hs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -, -, rfl⟩ := hs
  dsimp only at hsort
  simp only [key, sideKey, State.facts, State.sideFacts, hsort]
  rfl

theorem find?_congr' {α : Type} {p q : α → Bool} (l : List α) (h : ∀ x ∈ l, p x = q x) : l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.find?_cons]
    rw [h a (List.mem_cons_self ..), ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem tiers_agree {sys : System} (hn : sys.noNames = true) {s s' : State} (ha : State.Agree s s') :
    sys.tiers s = sys.tiers s' := by
  simp only [System.noNames, Bool.and_eq_true, List.all_eq_true] at hn
  have hms : ∀ fb, sys.mostSpecific s fb = sys.mostSpecific s' fb := by
    intro fb
    unfold System.mostSpecific
    apply find?_congr'
    intro x hx
    have := hn.2 x hx
    simp only [Situation.noNames, Bool.and_eq_true] at this
    rw [Guard.eval_agree ha this.1]
  have hf : s.finished = s'.finished := by
    rw [show s.finished = s.strip.finished from rfl, ha.1]; rfl
  have hd : s.depth = s'.depth := by
    rw [show s.depth = s.strip.depth from rfl, ha.1]; rfl
  simp only [System.tiers, System.tiersBy, hf, hd, hms]

theorem foldl_ext_mem {α β : Type} {f g : β → α → β} (l : List α) (init : β)
    (h : ∀ a ∈ l, ∀ acc, f acc a = g acc a) : l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [h a (List.mem_cons_self ..)]
    exact ih _ fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem offerTierNoting_agree {s s' : State} (ha : State.Agree s s') (partner : Thunk Bounds) (holdable tier : Nat)
    (taken : List Call) (rules : List Rule) (hr : ∀ r ∈ rules, r.guard.noNames = true) :
    System.offerTierNoting s partner holdable tier taken rules =
      System.offerTierNoting s' partner holdable tier taken rules := by
  have hl : ∀ c, s.legal c = s'.legal c := fun c => by
    rw [show s.legal c = s.strip.legal c from rfl, ha.1]; rfl
  have hat : ∀ p : CallPattern, p.at s = p.at s' := fun p => by
    rw [show p.at s = p.at s.strip from rfl, ha.1]; rfl
  have hfit : (s.sideFacts s.seat.side).fit = (s'.sideFacts s'.seat.side).fit := by
    rw [show s.sideFacts s.seat.side = s.strip.sideFacts s.strip.seat.side from rfl, ha.1]; rfl
  unfold System.offerTierNoting
  apply foldl_ext_mem
  intro r hm acc
  obtain ⟨a, seen⟩ := acc
  simp only [System.offerStep, Guard.eval_agree ha (hr r hm), hat, hl, hfit]

theorem offersNoting_agree {s s' : State} (ha : State.Agree s s') (ts : List Situation)
    (hts : ∀ x ∈ ts, x.noNames = true) (holdable : Nat) (partner : Thunk Bounds) :
    System.offersNoting s ts holdable partner = System.offersNoting s' ts holdable partner := by
  unfold System.offersNoting
  rw [foldl_ext_mem (g := System.offersStep s' holdable partner)]
  intro x hx acc
  have := hts x hx
  simp only [Situation.noNames, Bool.and_eq_true, List.all_eq_true] at this
  obtain ⟨a, taken, tier, seen⟩ := acc
  simp only [System.offersStep, offerTierNoting_agree ha partner holdable tier taken x.rules this.2]

/-- Alike states expand alike: the same offers, calls, checks and findings. -/
theorem expansion_agree {s s' : State} (ha : State.Agree s s') (ts : List Situation)
    (hts : ∀ x ∈ ts, x.noNames = true) : expansion s ts = expansion s' ts := by
  have hh : s.holdable = s'.holdable := by
    rw [show s.holdable = s.strip.holdable from rfl, ha.1]; rfl
  have hp : s.partnerBounds = s'.partnerBounds := by
    rw [show s.partnerBounds = s.strip.partnerBounds from rfl, ha.1]; rfl
  unfold expansion
  simp only [hh, hp, offersNoting_agree ha ts hts]

/-- The situations in tiers at a state are the system's. -/
theorem tiers_noNames {sys : System} (hn : sys.noNames = true) (s : State) :
    ∀ x ∈ sys.tiers s, x.noNames = true := by
  simp only [System.noNames, Bool.and_eq_true, List.all_eq_true] at hn
  intro x hx
  simp only [System.tiers, System.tiersBy] at hx
  have hm : ∀ fb y, sys.mostSpecific s fb = some y → y.noNames = true := by
    intro fb y hy
    exact hn.2 y (List.mem_of_find?_eq_some hy)
  split at hx
  · cases hx
  · split at hx
    · simp at hx; subst hx; exact hn.1
    · split at hx
      · rename_i y hy
        split at hx
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact hm _ _ hy
          · exact hm true x (by simpa using hx)
        · simp at hx; subst hx; exact hm _ _ hy
      · exact hm true x (by simpa using hx)

/-- After the same call with the same effects, reached alike states are alike. -/
theorem next_agree {s s' : State} (h : State.Inv s) (h' : State.Inv s') (ha : State.Agree s s') (ex : Expansion)
    (it : Item) : State.Agree (ex.next s it) (ex.next s' it) := by
  unfold Expansion.next System.advanceIn
  split <;> exact State.agree_step h h' ha _ _

/-- A tier's offers are of calls legal at the state. -/
theorem offerTier_legal (s : State) (partner : Thunk Bounds) (holdable tier : Nat) (taken : List Call)
    (rules : List Rule) :
    let o := (System.offerTierNoting s partner holdable tier taken rules).1
    (∀ x ∈ o.offers, s.legal x.call = true) ∧ (∀ x, o.catchAll = some x → s.legal x.call = true) := by
  unfold System.offerTierNoting
  suffices ∀ (acc : Offers × Array System.Notice),
      ((∀ x ∈ acc.1.offers, s.legal x.call = true) ∧ (∀ x, acc.1.catchAll = some x → s.legal x.call = true)) →
      let o := (rules.foldl (fun (acc, seen) r =>
        let fit := (s.sideFacts s.seat.side).fit
        match r.call.at s with
        | some c =>
          if !(r.guard.eval s && s.legal c) || taken.contains c then (acc, seen)
          else match (acc.offers ++ acc.catchAll.toList).find? (·.call == c) with
          | some x => (acc, seen.push (.duplicate r c x.rule))
          | none =>
            match r.needs fit with
            | none => (acc, match r.needsProblem fit with
              | some p => seen.push (.unreadable r c p)
              | none => seen)
            | some n =>
            let needs := n.resolve partner
            if r.catchAll then
              if acc.catchAll.isNone then ({ acc with catchAll := some (Offer.make r c tier needs) }, seen)
              else (acc, seen)
            else
              let m := needs.fastMask
              if m == 0 then
                (acc, if (r.needsText.splitOn "team").length > 1 then seen else seen.push (.unmeetable r c needs))
              else if m &&& holdable == 0 then (acc, seen)
              else ({ acc with offers := acc.offers ++ [Offer.make r c tier needs] }, seen)
        | none => (acc, seen)) acc).1
      (∀ x ∈ o.offers, s.legal x.call = true) ∧ (∀ x, o.catchAll = some x → s.legal x.call = true) from
    this _ ⟨by simp, by simp⟩
  intro acc hacc
  induction rules generalizing acc with
  | nil => exact hacc
  | cons r rs ih =>
    simp only [List.foldl_cons]
    apply ih
    obtain ⟨a, seen⟩ := acc
    obtain ⟨h1, h2⟩ := hacc
    simp only at h1 h2
    split
    · rename_i c _
      split
      · exact ⟨h1, h2⟩
      · rename_i hcond
        have hlc : s.legal c = true := by
          simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_imp, not_or] at hcond
          cases hl : s.legal c
          · exact absurd (by intro _; exact hl) hcond.1
          · rfl
        split
        · exact ⟨h1, h2⟩
        · split
          · exact ⟨h1, h2⟩
          · split
            · split
              · refine ⟨h1, fun x hx => ?_⟩
                simp only [Option.some.injEq] at hx; subst hx; exact hlc
              · exact ⟨h1, h2⟩
            · split
              · exact ⟨h1, h2⟩
              · split
                · exact ⟨h1, h2⟩
                · refine ⟨fun x hx => ?_, h2⟩
                  rcases List.mem_append.mp hx with hx | hx
                  · exact h1 x hx
                  · rw [List.mem_singleton] at hx; subst hx; exact hlc
    · exact ⟨h1, h2⟩

/-- Every offer at a state is of a call legal there. -/
theorem offersNoting_legal (s : State) (ts : List Situation) (holdable : Nat) (partner : Thunk Bounds) :
    let o := (System.offersNoting s ts holdable partner).1
    (∀ x ∈ o.offers, s.legal x.call = true) ∧ (∀ x, o.catchAll = some x → s.legal x.call = true) := by
  unfold System.offersNoting
  simp only
  generalize hinit : ((({} : Offers), ([] : List Call), 0, (#[] : Array System.Notice))) = init
  have hi : (∀ x ∈ init.1.offers, s.legal x.call = true) ∧ (∀ x, init.1.catchAll = some x → s.legal x.call = true) := by
    subst hinit; exact ⟨by simp, by simp⟩
  clear hinit
  induction ts generalizing init with
  | nil => exact hi
  | cons t ts ih =>
    simp only [List.foldl_cons]
    apply ih
    obtain ⟨a, taken, tier, seen⟩ := init
    obtain ⟨h1, h2⟩ := hi
    rw [System.offersStep]
    have ht := offerTier_legal s partner holdable tier taken t.rules
    generalize System.offerTierNoting s partner holdable tier taken t.rules = r at ht
    obtain ⟨o, more⟩ := r
    obtain ⟨h3, h4⟩ := ht
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rcases List.mem_append.mp hx with hx | hx
      · exact h1 x hx
      · exact h3 x hx
    · simp only [Option.or_eq_some_iff] at hx
      rcases hx with hx | ⟨_, hx⟩
      · exact h2 x hx
      · exact h4 x hx

/-- The item `expansionOf` makes of an offer. -/
def itemOf (o : Offers) (holdable : Nat) (ts : List Situation) (x : Offer × Bool) : Item :=
  { offer := x.1, catchAll := x.2,
    priority := if x.2 = true then x.1.rule.priority - tierStep * ((ts.length - 1 : Nat) : Int) * 2
      else x.1.rule.priority - tierStep * x.1.tier,
    shown := System.shownBy o holdable holdable x.1.call }

/-- Every call the walk follows from a position is legal there. -/
theorem items_legal (s : State) (ts : List Situation) {it : Item} (hit : it ∈ (expansion s ts).items) :
    s.legal it.offer.call = true := by
  have hl := offersNoting_legal s ts s.holdable (Thunk.mk fun _ => s.partnerBounds)
  unfold expansion at hit
  simp only at hit hl
  generalize System.offersNoting s ts s.holdable (Thunk.mk fun _ => s.partnerBounds) = r at hit hl
  obtain ⟨o, notices⟩ := r
  simp only at hl hit
  obtain ⟨h1, h2⟩ := hl
  unfold expansionOf at hit
  simp only [Id.run] at hit
  rw [forIn_eq_foldl_of _ _ _ (fun acc (x : Offer × Bool) =>
      if (System.shownBy o s.holdable s.holdable x.1.call &&& s.holdable == 0) = true then acc
      else acc.push (itemOf o s.holdable ts x)) (by intros; split <;> rfl)] at hit
  simp only [pure, bind] at hit
  have hall : ∀ x ∈ List.map (fun x => (x, false)) o.offers ++ List.map (fun x => (x, true)) o.catchAll.toList,
      s.legal x.1.call = true := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact h1 y hy
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact h2 y (by simpa using hy)
  generalize List.map (fun x => (x, false)) o.offers ++ List.map (fun x => (x, true)) o.catchAll.toList = l at hit hall
  suffices ∀ acc : Array Item, (∀ i ∈ acc, s.legal i.offer.call = true) →
      ∀ i ∈ l.foldl (fun acc (x : Offer × Bool) =>
        if (System.shownBy o s.holdable s.holdable x.1.call &&& s.holdable == 0) = true then acc
        else acc.push (itemOf o s.holdable ts x)) acc, s.legal i.offer.call = true from
    this #[] (by simp) it hit
  intro acc hacc
  clear hit
  induction l generalizing acc with
  | nil => exact hacc
  | cons x l ih =>
    simp only [List.foldl_cons]
    apply ih (fun y hy => hall y (List.mem_cons_of_mem _ hy))
    split
    · exact hacc
    · intro i hi
      rcases Array.mem_push.mp hi with hi | rfl
      · exact hacc i hi
      · exact hall x (List.mem_cons_self ..)

theorem next_step (ex : Expansion) (s : State) (it : Item) : ∃ e, ex.next s it = s.step it.offer.call e := by
  unfold Expansion.next System.advanceIn
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- A call the walk follows from a reached position leads to a reached one. -/
theorem reach_next {s : State} (hr : State.Reach s) (ts : List Situation) {it : Item}
    (hit : it ∈ (expansion s ts).items) : State.Reach ((expansion s ts).next s it) := by
  obtain ⟨e, he⟩ := next_step (expansion s ts) s it
  rw [he]
  exact State.Reach.step e hr (items_legal s ts hit)

/-- Sharing: two reached positions with one key are in the same situations,
expand alike, and each call the walk follows leads from both to reached
positions with one key again. -/
theorem share {sys : System} (hn : sys.noNames = true) {s s' : State} (hr : State.Reach s) (hr' : State.Reach s')
    (hk : key s = key s') :
    sys.tiers s' = sys.tiers s ∧ expansion s' (sys.tiers s) = expansion s (sys.tiers s) ∧
      ∀ it ∈ (expansion s (sys.tiers s)).items,
        State.Reach ((expansion s (sys.tiers s)).next s it) ∧ State.Reach ((expansion s (sys.tiers s)).next s' it) ∧
        key ((expansion s (sys.tiers s)).next s it) = key ((expansion s (sys.tiers s)).next s' it) := by
  have ha := agree_of_key hr.inv hr'.inv hk
  have hts := tiers_noNames hn s
  have hex := expansion_agree ha (sys.tiers s) hts
  refine ⟨(tiers_agree hn ha).symm, hex.symm, fun it hit => ⟨reach_next hr _ hit, ?_, ?_⟩⟩
  · obtain ⟨e, he⟩ := next_step (expansion s (sys.tiers s)) s' it
    rw [he]
    refine State.Reach.step e hr' ?_
    rw [hex] at hit
    have := items_legal s' _ hit
    exact this
  · exact key_of_agree (next_agree hr.inv hr'.inv ha _ it)

end Bid.Build
