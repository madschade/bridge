import Bid.Spec.Language.Guard

/-!
The states an auction from North's deal reaches (`State.Reach`), what holds at
each (`State.Inv`), and when two of them read alike.

- `inv_start`, `inv_step`: `Inv` holds at the start and after every legal call,
  whatever the call shows and does.
- `runsFromDouble_eq`: at such a state a bid runs from a double exactly when the
  standing bid is the bidder's side's and doubled.
- `State.Agree`: two states alike but for their last two actions and the order
  of their flags. `agree_step`: reached states alike stay alike after the same
  call with the same effects.
- `Guard.eval_agree`: alike states read every guard alike that has no literal
  list of names (`Guard.noNames`).
-/
namespace Bid
namespace State

theorem facts_step (s : State) (c : Call) (e : Effects) (x : Seat) :
    (s.step c e).facts x =
      if x = s.seat then s.stepCaller c e (s.facts s.seat)
      else if x = s.seat.partner then stepPartner c (s.facts x)
      else s.facts x := by
  obtain ⟨seat, seats, sides⟩ := s
  cases seat <;> cases x <;> simp [step, facts, BySeat.modify, BySeat.set, BySeat.get, Seat.partner, Seat.after,
    Seat.ofOrder, Seat.order]

theorem sideFacts_step (s : State) (c : Call) (e : Effects) (t : Side) :
    (s.step c e).sideFacts t =
      if t = s.seat.side then stepOwnSide s.seat c e (s.sideFacts t)
      else stepOtherSide c (s.sideFacts t) := by
  obtain ⟨seat, seats, sides⟩ := s
  cases seat <;> cases t <;> simp [step, sideFacts, BySide.modify, BySide.set, BySide.get, Seat.side, Side.other]

/-- Where the last two calls other than pass stand, given the standing bid
`b` by `by_`: undoubled, the bid was the last of them; doubled, the bid then
the double by the other side; redoubled, the double then the redouble by the
bidder's side. -/
def LastActs (s : State) (b : Bid) (by_ : Seat) : Prop :=
  match s.doubled with
  | .undoubled => s.lastActions.head? = some (by_, .bid b)
  | .doubled => ∃ d, s.lastActions = [(d, .double), (by_, .bid b)] ∧ d.side ≠ by_.side
  | .redoubled => ∃ r d, s.lastActions = [(r, .redouble), (d, .double)] ∧ d.side ≠ by_.side ∧ r.side = by_.side

/-- What holds of every state an auction from North's deal reaches. -/
structure Inv (s : State) : Prop where
  leading : s.leadingPasses = 0
  seatDepth : s.seat = Seat.north.after s.depth
  depthCalls : s.depth = (Seat.all.map fun x => (s.facts x).calls).sum
  acted : ∀ x, (s.facts x).acted = ((s.facts x).lastBid.isSome || decide ((s.facts x).competed > 0))
  lastCallNone : ∀ x, (s.facts x).lastCall = none ↔ (s.facts x).calls = 0
  lastCallBid : ∀ x b, (s.facts x).lastCall = some (.bid b) → (s.facts x).lastBid.map (·.1) = some b
  spe0 : ∀ x, (s.facts x).sincePartnerEntered = some 0 →
    (s.facts x.partner).lastCall.any enters = true ∧ (s.seat = x ∨ s.seat = x.rho)
  speNone : ∀ x, (s.facts x).sincePartnerEntered = none → (s.facts x.partner).lastCall.all (!enters ·) = true
  standingNone : s.standing = none →
    s.lastActions = [] ∧ s.doubled = .undoubled ∧ ∀ x, (s.facts x).lastBid = none
  standingSome : ∀ b by_, s.standing = some (b, by_) →
    (s.facts by_).lastBid.map (·.1) = some b ∧
    (∀ x, x ≠ by_ → ∀ p ∈ (s.facts x).lastBid, p.1.rank < b.rank) ∧
    (s.sideFacts by_.side).firstActor.isSome = true ∧ s.LastActs b by_
  actors : ∀ p ∈ s.lastActions, (s.sideFacts p.1.side).firstActor.isSome = true
  flagsNodup : s.flags.Nodup

theorem inv_start : Inv (State.start .north) where
  leading := rfl
  seatDepth := rfl
  depthCalls := rfl
  acted x := by cases x <;> rfl
  lastCallNone x := by cases x <;> simp [start, facts, BySeat.all, BySeat.get]
  lastCallBid x b h := by cases x <;> simp [start, facts, BySeat.all, BySeat.get] at h
  spe0 x h := by cases x <;> simp [start, facts, BySeat.all, BySeat.get] at h
  speNone x _ := by cases x <;> rfl
  standingNone _ := ⟨rfl, rfl, fun x => by cases x <;> rfl⟩
  standingSome b by_ h := by simp [start] at h
  actors p hp := by simp [start] at hp
  flagsNodup := List.nodup_nil

theorem partner_ne (x : Seat) : x.partner ≠ x := by cases x <;> decide
theorem ne_partner (x : Seat) : x ≠ x.partner := by cases x <;> decide

/-- What a legal call needs. -/
theorem legal_cases {s : State} {c : Call} (h : s.legal c = true) :
    s.finished = false ∧
    match c with
    | .pass => True
    | .bid b => ∀ t by_, s.standing = some (t, by_) → b.rank > t.rank
    | .double => ∃ t by_, s.standing = some (t, by_) ∧ by_.side ≠ s.seat.side ∧ s.doubled = .undoubled
    | .redouble => ∃ t by_, s.standing = some (t, by_) ∧ by_.side = s.seat.side ∧ s.doubled = .doubled := by
  unfold legal at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1, ?_⟩
  obtain ⟨_, h⟩ := h
  cases c <;> rcases hs : s.standing with _ | ⟨t, by_⟩ <;> simp_all
  all_goals exact ⟨t, by_, ⟨rfl, rfl⟩, by simp_all⟩

theorem foldl_add_nodup (sets fs : List String) (h : fs.Nodup) :
    (sets.foldl (fun fs x => if fs.contains x then fs else fs ++ [x]) fs).Nodup := by
  induction sets generalizing fs with
  | nil => exact h
  | cons x xs ih =>
    rw [List.foldl_cons]; apply ih; split
    · exact h
    · rename_i hx
      rw [List.nodup_append]
      refine ⟨h, by simp, ?_⟩
      intro a ha b hb; rw [List.mem_singleton] at hb; subst hb
      intro he; subst he; simp [ha] at hx

theorem sum_calls_step (s : State) (c : Call) (e : Effects) :
    (Seat.all.map fun x => ((s.step c e).facts x).calls).sum =
      (Seat.all.map fun x => (s.facts x).calls).sum + 1 := by
  simp only [facts_step]
  cases hs : s.seat <;> simp [Seat.all, stepCaller, stepPartner, Seat.partner, Seat.after, Seat.ofOrder, Seat.order] <;>
    omega

theorem side_eq_other {a b : Side} (h : a ≠ b) : a = b.other := by
  cases a <;> cases b <;> simp_all [Side.other]

/-- A double or redouble comes after the other side has acted. -/
theorem theirFirst_of_double {s : State} {c : Call} (h : Inv s) (hl : s.legal c = true)
    (hc : c = .double ∨ c = .redouble) : (s.sideFacts s.seat.side.other).firstActor.isSome = true := by
  obtain ⟨_, hm⟩ := legal_cases hl
  rcases hc with rfl | rfl
  · obtain ⟨t, by_, hs, hside, _⟩ := hm
    obtain ⟨_, _, hf, _⟩ := h.standingSome t by_ hs
    rwa [← side_eq_other (a := by_.side) (b := s.seat.side) hside]
  · obtain ⟨t, by_, hs, hside, hd⟩ := hm
    obtain ⟨_, _, _, hla⟩ := h.standingSome t by_ hs
    unfold LastActs at hla; rw [hd] at hla
    obtain ⟨d, hl', hds⟩ := hla
    have := h.actors (d, .double) (by rw [hl']; simp)
    rw [side_eq_other (a := d.side) (b := s.seat.side) (hside ▸ hds)] at this
    exact this

theorem inv_acted {s : State} {c : Call} {e : Effects} (h : Inv s) (hl : s.legal c = true) (x : Seat) :
    ((s.step c e).facts x).acted =
      (((s.step c e).facts x).lastBid.isSome || decide (((s.step c e).facts x).competed > 0)) := by
  rw [facts_step]
  split
  · rename_i hx; subst hx
    have ha := h.acted s.seat
    cases c with
    | pass => simpa [stepCaller, Call.acts] using ha
    | bid b => simp [stepCaller, Call.acts]
    | double =>
      have := theirFirst_of_double h hl (Or.inl rfl)
      simp [stepCaller, Call.acts, this]
    | redouble =>
      have := theirFirst_of_double h hl (Or.inr rfl)
      simp [stepCaller, Call.acts, this]
  · split
    · simpa [stepPartner] using h.acted x
    · exact h.acted x

theorem inv_lastCallNone {s : State} {c : Call} {e : Effects} (h : Inv s) (x : Seat) :
    ((s.step c e).facts x).lastCall = none ↔ ((s.step c e).facts x).calls = 0 := by
  rw [facts_step]
  split
  · simp [stepCaller]
  · split
    · simpa [stepPartner] using h.lastCallNone x
    · exact h.lastCallNone x

theorem inv_lastCallBid {s : State} {c : Call} {e : Effects} (h : Inv s) (x : Seat) (b : Bid) :
    ((s.step c e).facts x).lastCall = some (.bid b) → ((s.step c e).facts x).lastBid.map (·.1) = some b := by
  rw [facts_step]
  split
  · intro hc; cases c <;> simp_all [stepCaller]
  · split
    · simpa [stepPartner] using h.lastCallBid x b
    · exact h.lastCallBid x b

theorem inv_spe0 {s : State} {c : Call} {e : Effects} (h : Inv s) (x : Seat) :
    ((s.step c e).facts x).sincePartnerEntered = some 0 →
      ((s.step c e).facts x.partner).lastCall.any enters = true ∧ ((s.step c e).seat = x ∨ (s.step c e).seat = x.rho) := by
  have h0 := h.spe0 x
  rw [facts_step, facts_step, seat_step]
  generalize hs0 : s.seat = s0 at h0
  cases s0 <;> cases x <;>
    simp_all [stepCaller, stepPartner, Seat.partner, Seat.after, Seat.ofOrder, Seat.order, Seat.lho, Seat.rho] <;>
    (try split) <;> simp_all

theorem inv_speNone {s : State} {c : Call} {e : Effects} (h : Inv s) (x : Seat) :
    ((s.step c e).facts x).sincePartnerEntered = none →
      ((s.step c e).facts x.partner).lastCall.all (!enters ·) = true := by
  have h0 := h.speNone x
  rw [facts_step, facts_step]
  generalize hs0 : s.seat = s0 at h0
  cases s0 <;> cases x <;>
    simp_all [stepCaller, stepPartner, Seat.partner, Seat.after, Seat.ofOrder, Seat.order] <;>
    (try split) <;> simp_all <;>
    (intro hn; rename_i hh; cases hc : enters c <;> simp_all)

theorem firstActor_own (seat : Seat) (c : Call) (e : Effects) (f : SideFacts) :
    (stepOwnSide seat c e f).firstActor = if f.firstActor.isNone && c.acts then some seat else f.firstActor := rfl

theorem firstActor_other (c : Call) (f : SideFacts) : (stepOtherSide c f).firstActor = f.firstActor := by
  unfold stepOtherSide; split <;> rfl

theorem firstActor_keep (s : State) (c : Call) (e : Effects) (t : Side)
    (h : (s.sideFacts t).firstActor.isSome = true) : ((s.step c e).sideFacts t).firstActor.isSome = true := by
  rw [sideFacts_step]
  split
  · rw [firstActor_own]; split <;> simp_all
  · rw [firstActor_other]; exact h

theorem firstActor_acts (s : State) (c : Call) (e : Effects) (hc : c.acts = true) :
    ((s.step c e).sideFacts s.seat.side).firstActor.isSome = true := by
  rw [sideFacts_step, ite_eq_left_iff.mpr (fun h => absurd rfl h), firstActor_own]
  split
  · rfl
  · rename_i hn; simp only [hc, Bool.and_true, Bool.not_eq_true, Option.isNone_eq_false_iff] at hn; exact hn

theorem inv_actors {s : State} {c : Call} {e : Effects} (h : Inv s) :
    ∀ p ∈ (s.step c e).lastActions, ((s.step c e).sideFacts p.1.side).firstActor.isSome = true := by
  intro p hp
  simp only [step] at hp
  split at hp
  · rename_i hc
    rcases List.mem_cons.mp (List.mem_of_mem_take hp) with rfl | hp
    · exact firstActor_acts s c e hc
    · exact firstActor_keep s c e _ (h.actors p hp)
  · exact firstActor_keep s c e _ (h.actors p hp)

theorem lastBid_other {s : State} {c : Call} {e : Effects} {x : Seat} (hx : x ≠ s.seat) :
    ((s.step c e).facts x).lastBid = (s.facts x).lastBid := by
  rw [facts_step]; simp only [hx, ↓reduceIte]; split <;> rfl

theorem lastBid_caller_nonbid {s : State} {c : Call} {e : Effects} (hc : c.isBid = false) :
    ((s.step c e).facts s.seat).lastBid = (s.facts s.seat).lastBid := by
  rw [facts_step, ite_eq_left_iff.mpr (fun h => absurd rfl h)]; cases c <;> simp_all [stepCaller, Call.isBid]

theorem lastBid_nonbid {s : State} {c : Call} {e : Effects} (hc : c.isBid = false) (x : Seat) :
    ((s.step c e).facts x).lastBid = (s.facts x).lastBid := by
  by_cases hx : x = s.seat
  · subst hx; exact lastBid_caller_nonbid hc
  · exact lastBid_other hx

theorem inv_standingNone {s : State} {c : Call} {e : Effects} (h : Inv s) (hl : s.legal c = true) :
    (s.step c e).standing = none →
      (s.step c e).lastActions = [] ∧ (s.step c e).doubled = .undoubled ∧ ∀ x, ((s.step c e).facts x).lastBid = none := by
  intro hs
  obtain ⟨_, hm⟩ := legal_cases hl
  cases c with
  | bid b => simp [step] at hs
  | double => obtain ⟨t, by_, h1, _⟩ := hm; simp [step, h1] at hs
  | redouble => obtain ⟨t, by_, h1, _⟩ := hm; simp [step, h1] at hs
  | pass =>
    have hs' : s.standing = none := by simpa [step] using hs
    obtain ⟨h1, h2, h3⟩ := h.standingNone hs'
    refine ⟨by simp [step, Call.acts, h1], by simp [step, h2], fun x => ?_⟩
    rw [lastBid_nonbid rfl]; exact h3 x

theorem inv_standingSome {s : State} {c : Call} {e : Effects} (h : Inv s) (hl : s.legal c = true) :
    ∀ b by_, (s.step c e).standing = some (b, by_) →
      ((s.step c e).facts by_).lastBid.map (·.1) = some b ∧
      (∀ x, x ≠ by_ → ∀ p ∈ ((s.step c e).facts x).lastBid, p.1.rank < b.rank) ∧
      ((s.step c e).sideFacts by_.side).firstActor.isSome = true ∧ (s.step c e).LastActs b by_ := by
  intro b by_ hs
  obtain ⟨_, hm⟩ := legal_cases hl
  cases c with
  | bid b' =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    refine ⟨?_, ?_, firstActor_acts s _ e rfl, ?_⟩
    · rw [facts_step]; simp [stepCaller]
    · intro x hx p hp
      rw [lastBid_other hx] at hp
      rcases hst : s.standing with _ | ⟨t, by0⟩
      · rw [(h.standingNone hst).2.2 x] at hp; cases hp
      · have hgt := hm t by0 hst
        obtain ⟨h1, h2, _⟩ := h.standingSome t by0 hst
        by_cases hx0 : x = by0
        · subst hx0
          rw [hp] at h1; simp at h1; rw [h1]; exact hgt
        · exact Nat.lt_trans (h2 x hx0 p hp) hgt
    · simp [LastActs, step, Call.acts]
  | pass =>
    have hs' : s.standing = some (b, by_) := by simpa [step] using hs
    obtain ⟨h1, h2, h3, h4⟩ := h.standingSome b by_ hs'
    refine ⟨by rw [lastBid_nonbid rfl]; exact h1, fun x hx p hp => h2 x hx p (by rwa [lastBid_nonbid rfl] at hp),
      firstActor_keep s _ e _ h3, ?_⟩
    unfold LastActs at h4 ⊢
    simpa [step, Call.acts] using h4
  | double =>
    have hs' : s.standing = some (b, by_) := by simpa [step] using hs
    obtain ⟨t, by0, hst, hside, hd⟩ := hm
    rw [hst] at hs'; simp only [Option.some.injEq, Prod.mk.injEq] at hs'; obtain ⟨rfl, rfl⟩ := hs'
    obtain ⟨h1, h2, h3, h4⟩ := h.standingSome t by0 hst
    refine ⟨by rw [lastBid_nonbid rfl]; exact h1, fun x hx p hp => h2 x hx p (by rwa [lastBid_nonbid rfl] at hp),
      firstActor_keep s _ e _ h3, ?_⟩
    unfold LastActs at h4 ⊢
    rw [hd] at h4
    obtain ⟨rest, hr⟩ : ∃ rest, s.lastActions = (by0, .bid t) :: rest := by
      cases hla : s.lastActions with
      | nil => rw [hla] at h4; cases h4
      | cons a rest => rw [hla] at h4; simp at h4; exact ⟨rest, by rw [h4]⟩
    simp only [step, Call.acts, ↓reduceIte, hr]
    exact ⟨s.seat, by simp, fun he => hside (he.symm)⟩
  | redouble =>
    have hs' : s.standing = some (b, by_) := by simpa [step] using hs
    obtain ⟨t, by0, hst, hside, hd⟩ := hm
    rw [hst] at hs'; simp only [Option.some.injEq, Prod.mk.injEq] at hs'; obtain ⟨rfl, rfl⟩ := hs'
    obtain ⟨h1, h2, h3, h4⟩ := h.standingSome t by0 hst
    refine ⟨by rw [lastBid_nonbid rfl]; exact h1, fun x hx p hp => h2 x hx p (by rwa [lastBid_nonbid rfl] at hp),
      firstActor_keep s _ e _ h3, ?_⟩
    unfold LastActs at h4 ⊢
    rw [hd] at h4
    obtain ⟨d, hla, hds⟩ := h4
    simp only [step, Call.acts, ↓reduceIte, hla]
    exact ⟨s.seat, d, by simp, hds, hside.symm⟩

/-- A legal call keeps `Inv`. -/
theorem inv_step {s : State} {c : Call} (e : Effects) (h : Inv s) (hl : s.legal c = true) : Inv (s.step c e) where
  leading := h.leading
  seatDepth := by rw [seat_step, depth_step, h.seatDepth, Seat.lho_after]
  depthCalls := by rw [depth_step, h.depthCalls, sum_calls_step]
  acted := inv_acted h hl
  lastCallNone := inv_lastCallNone h
  lastCallBid := inv_lastCallBid h
  spe0 := inv_spe0 h
  speNone := inv_speNone h
  standingNone := inv_standingNone h hl
  standingSome := inv_standingSome h hl
  actors := inv_actors h
  flagsNodup := foldl_add_nodup _ _ h.flagsNodup

/-- The states an auction from North's deal reaches, by legal calls, whatever
each call shows and does. -/
inductive Reach : State → Prop where
  | start : Reach (State.start .north)
  | step {s : State} {c : Call} (e : Effects) : Reach s → s.legal c = true → Reach (s.step c e)

theorem Reach.inv {s : State} (h : Reach s) : Inv s := by
  induction h with
  | start => exact inv_start
  | step e _ hl ih => exact inv_step e ih hl

/-- A bid by `x` was a run from a double exactly when the standing bid is its
side's and doubled. -/
theorem runsFromDouble_eq {s : State} (h : Inv s) (x : Seat) :
    s.runsFromDouble x = (s.doubled == .doubled && s.standing.any (·.2.side == x.side)) := by
  unfold runsFromDouble
  rcases hst : s.standing with _ | ⟨b, by_⟩
  · obtain ⟨h1, h2, _⟩ := h.standingNone hst
    simp [h1, h2]
  · obtain ⟨_, _, _, h4⟩ := h.standingSome b by_ hst
    unfold LastActs at h4
    cases hd : s.doubled <;> rw [hd] at h4
    · cases hla : s.lastActions with
      | nil => simp
      | cons a rest =>
        rw [hla] at h4; simp at h4; subst h4
        simp
    · obtain ⟨d, hla, hds⟩ := h4
      rw [hla]; simp only [Option.any_some, beq_self_eq_true, Bool.true_and]
      cases hb : by_.side <;> cases hdx : d.side <;> cases hx : x.side <;> simp_all
    · obtain ⟨r, d, hla, _⟩ := h4
      rw [hla]; simp

/-- A state without its last actions and flags. -/
def strip (s : State) : State := { s with lastActions := [], flags := [] }

/-- Two states alike but for their last actions and the order of their flags. -/
def Agree (s s' : State) : Prop := s.strip = s'.strip ∧ s.flags.Perm s'.flags

theorem foldl_add_perm (sets : List String) {fs fs' : List String} (h : fs.Perm fs') :
    (sets.foldl (fun fs x => if fs.contains x then fs else fs ++ [x]) fs).Perm
      (sets.foldl (fun fs x => if fs.contains x then fs else fs ++ [x]) fs') := by
  induction sets generalizing fs fs' with
  | nil => exact h
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons]
    apply ih
    have hc : fs.contains x = fs'.contains x := by
      rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, h.mem_iff]
    rw [hc]; split
    · exact h
    · exact h.append_right _

/-- States alike but for their last actions and flag order, both reached,
stay alike after the same call with the same effects. -/
theorem agree_step {s s' : State} (h : Inv s) (h' : Inv s') (ha : Agree s s') (c : Call) (e : Effects) :
    Agree (s.step c e) (s'.step c e) := by
  obtain ⟨hs, hp⟩ := ha
  refine ⟨?_, foldl_add_perm _ hp⟩
  have hr : ∀ x, s.runsFromDouble x = s'.runsFromDouble x := by
    intro x
    rw [runsFromDouble_eq h, runsFromDouble_eq h']
    have h1 : s.doubled = s'.doubled := by have := congrArg State.doubled hs; exact this
    have h2 : s.standing = s'.standing := by have := congrArg State.standing hs; exact this
    rw [h1, h2]
  obtain ⟨seat, seats, sides, op, st, d, tp, dp, la, fl, lp⟩ := s
  obtain ⟨seat', seats', sides', op', st', d', tp', dp', la', fl', lp'⟩ := s'
  simp only [strip, State.mk.injEq] at hs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -, -, rfl⟩ := hs
  simp only [step, strip, State.mk.injEq, true_and, and_true]
  congr 2
  funext f
  have := hr seat
  simp only [stepCaller, sideFacts, this]
  rfl

theorem read_strip (s : State) {f : Field} (hf : f ≠ .flags) : s.read f = s.strip.read f := by
  cases f <;> first | rfl | exact absurd rfl hf

end State

/-- No literal list of names: what a guard compares a state's flags with
is only another reading of them. -/
def Expr.noNames : Expr → Bool
  | .lit (.names _) => false
  | .part e _ => e.noNames
  | _ => true

def Among.noNames : Among → Bool
  | .expr e => e.noNames
  | _ => true

def Guard.noNames : Guard → Bool
  | .yes => true
  | .and g h | .or g h => g.noNames && h.noNames
  | .not g => g.noNames
  | .holds e => e.noNames
  | .cmp _ a b => a.noNames && b.noNames
  | .mem e among => e.noNames && among.noNames

theorem State.read_names (s : State) {f : Field} (hf : f ≠ .flags) (l : List String) :
    s.read f ≠ some (.names l) := by
  intro h
  cases f with
  | seat w sf =>
    cases sf <;> simp only [State.read, State.readSeat] at h <;> (try cases h) <;>
      (try (simp only [Option.map_eq_some_iff] at h; obtain ⟨_, _, h⟩ := h; cases h))
  | side t sf =>
    cases sf <;> simp only [State.read, State.readSide] at h <;> (try cases h) <;>
      (try (simp only [Option.map_eq_some_iff] at h; obtain ⟨_, _, h⟩ := h; cases h))
  | flags => exact hf rfl
  | _ =>
    simp only [State.read] at h <;> (try cases h) <;>
      (try (simp only [Option.map_eq_some_iff] at h; obtain ⟨_, _, h⟩ := h; cases h))

/-- What an expression reads at alike states: the same value, no list of
names, or each state's own flags. -/
def SameAt (s s' : State) (v v' : Option Value) : Prop :=
  (v = v' ∧ ∀ l, v ≠ some (.names l)) ∨ (v = some (.names s.flags) ∧ v' = some (.names s'.flags))

theorem Part.read_names (p : Part) (v : Value) (l : List String) : p.read v ≠ some (.names l) := by
  cases p <;> cases v <;> simp [Part.read] <;> (try split) <;> simp_all
  all_goals (intro h; cases h)

theorem Expr.eval_same {s s' : State} (ha : State.Agree s s') {e : Expr} (he : e.noNames = true) :
    SameAt s s' (e.eval s) (e.eval s') := by
  obtain ⟨hs, hp⟩ := ha
  induction e with
  | field f =>
    by_cases hf : f = .flags
    · subst hf; right; exact ⟨rfl, rfl⟩
    · left
      simp only [Expr.eval]
      rw [s.read_strip hf, s'.read_strip hf, hs]
      exact ⟨rfl, fun l => s'.strip.read_names hf l⟩
  | part e p ih =>
    simp only [Expr.noNames] at he
    left
    simp only [Expr.eval]
    rcases ih he with ⟨heq, _⟩ | ⟨h1, h2⟩
    · rw [heq]
      refine ⟨rfl, fun l h => ?_⟩
      cases hv : e.eval s' with
      | none => rw [hv] at h; cases h
      | some v => rw [hv] at h; exact Part.read_names p v l h
    · rw [h1, h2]
      have hlen := hp.length_eq
      refine ⟨by cases p <;> simp [Part.read, hlen], fun l h => ?_⟩
      exact Part.read_names p _ l (by simpa using h)
  | lit v =>
    left; refine ⟨rfl, fun l h => ?_⟩
    cases v <;> simp_all [Expr.noNames, Expr.eval]
  | who w =>
    left
    have : s.seat = s'.seat := by have := congrArg State.seat hs; exact this
    simp [Expr.eval, this]

theorem Cmp.holds_names (op : Cmp) (l l' : List String) :
    op.holds (.names l) (.names l) = op.holds (.names l') (.names l') := by
  cases op <;> simp [Cmp.holds, Value.order?]

theorem Cmp.holds_names_right (op : Cmp) (x : Value) (hx : ∀ l, x ≠ .names l) (l l' : List String) :
    op.holds x (.names l) = op.holds x (.names l') := by
  have h1 : ∀ l, (x == .names l) = false := fun l => by simp [hx l]
  cases op <;> simp only [Cmp.holds, bne, h1, Value.order?] <;> (try split) <;> rfl

theorem Cmp.holds_names_left (op : Cmp) (x : Value) (hx : ∀ l, x ≠ .names l) (l l' : List String) :
    op.holds (.names l) x = op.holds (.names l') x := by
  have h1 : ∀ l, (Value.names l == x) = false := fun l => by simp [Ne.symm (hx l)]
  cases op <;> simp only [Cmp.holds, bne, h1, Value.order?] <;> (try split) <;> rfl

theorem Among.holds_plain {s s' : State} (ha : State.Agree s s') {among : Among} (hn : among.noNames = true)
    (v : Value) : among.holds s v = among.holds s' v := by
  have hseat : s.seat = s'.seat := by have := congrArg State.seat ha.1; exact this
  cases among with
  | expr e =>
    simp only [Among.noNames] at hn
    simp only [Among.holds]
    rcases Expr.eval_same ha hn with ⟨heq, _⟩ | ⟨h1, h2⟩
    · rw [heq]
    · rw [h1, h2]
      cases v <;> simp [ha.2.mem_iff]
  | team t => simp [Among.holds, hseat]
  | _ => rfl

theorem Among.holds_names (s s' : State) (among : Among) (l l' : List String) :
    among.holds s (.names l) = among.holds s' (.names l') := by
  cases among <;> simp [Among.holds]

/-- Alike states read every guard without a literal list of names alike. -/
theorem Guard.eval_agree {s s' : State} (ha : State.Agree s s') {g : Guard} (hg : g.noNames = true) :
    g.eval s = g.eval s' := by
  induction g with
  | yes => rfl
  | and g h ihg ihh =>
    simp only [Guard.noNames, Bool.and_eq_true] at hg
    simp [Guard.eval, ihg hg.1, ihh hg.2]
  | or g h ihg ihh =>
    simp only [Guard.noNames, Bool.and_eq_true] at hg
    simp [Guard.eval, ihg hg.1, ihh hg.2]
  | not g ih => simp [Guard.eval, ih hg]
  | holds e =>
    simp only [Guard.eval]
    rcases Expr.eval_same ha hg with ⟨heq, _⟩ | ⟨h1, h2⟩
    · rw [heq]
    · rw [h1, h2]
  | cmp op a b =>
    simp only [Guard.noNames, Bool.and_eq_true] at hg
    simp only [Guard.eval]
    rcases Expr.eval_same ha hg.1 with ⟨ha', hna⟩ | ⟨ha1, ha2⟩ <;>
      rcases Expr.eval_same ha hg.2 with ⟨hb', hnb⟩ | ⟨hb1, hb2⟩
    · rw [ha', hb']
    · rw [ha', hb1, hb2]
      cases hx : a.eval s' with
      | none => rfl
      | some x => exact Cmp.holds_names_right op x (fun l h => hna l (by rw [ha', hx, h])) _ _
    · rw [ha1, ha2, hb']
      cases hx : b.eval s' with
      | none => rfl
      | some x => exact Cmp.holds_names_left op x (fun l h => hnb l (by rw [hb', hx, h])) _ _
    · rw [ha1, ha2, hb1, hb2]; exact Cmp.holds_names op _ _
  | mem e among =>
    simp only [Guard.noNames, Bool.and_eq_true] at hg
    simp only [Guard.eval]
    rcases Expr.eval_same ha hg.1 with ⟨heq, _⟩ | ⟨h1, h2⟩
    · rw [heq]
      cases e.eval s' with
      | none => rfl
      | some v => exact Among.holds_plain ha hg.2 v
    · rw [h1, h2]; exact Among.holds_names _ _ _ _ _

end Bid
