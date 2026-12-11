import Bid.Hands.Bounds

/-!
Partnership totals: a bound on what the two hands hold together, turned into a
constraint on this hand from what partner is known to hold. Facing a 15-17
1NT, `team-hcp 25+` is `hcp 10+`; `team S 8+` facing a promised five spades is
`S 3+`.

`team-aces` and `team-kings` read partner's count as a set: after "none or all
four", 0 or 4. A hand qualifies when the total is in range whichever holding
partner can have opposite it, as the deck allows: four aces, four kings, and
`qjHcp` of queens and jacks between the two hands. A hand opposite which partner
can hold nothing never occurs; it goes whichever way keeps the bound simplest.
-/

namespace Bid

/-- Which of partner's values a total counts on: the least, the most, or the
median. -/
inductive Reading where
  | least | most | middle
  deriving DecidableEq, Repr

def Reading.of : Reading → Spread → Nat
  | .least, s => s.lo
  | .most, s => s.hi
  | .middle, s => s.mid

inductive Total where
  /-- `team S 8+`: our cards in the suit and partner's fewest. -/
  | length (s : Suit)
  /-- `team-hcp 25+`: our HCP and partner's. -/
  | hcp (r : Reading)
  /-- `team-sp 25+`: our support points in the trump and partner's strength. -/
  | sp (trump : Suit) (r : Reading)
  | aces
  | kings
  deriving DecidableEq, Repr

namespace Range

/-- Both ends moved by `d`. A floor at or below zero is no floor; a ceiling
below zero is kept, and admits no hand. -/
def shift (r : Range) (d : Int) : Range :=
  ⟨r.min.bind fun lo => if lo + d ≤ 0 then none else some (lo + d), r.max.map (· + d)⟩

/-- A range moved down by `k` holds `v` when the range holds `v + k`. -/
theorem contains_shift (r : Range) (k v : Nat) :
    (r.shift (-(k : Int))).contains v = r.contains (v + k) := by
  obtain ⟨lo, hi⟩ := r
  rw [Bool.eq_iff_iff]
  cases lo <;> cases hi <;> simp only [shift, contains, Option.bind_none, Option.bind_some,
    Option.map_none, Option.map_some] <;> (try split) <;>
    simp [Option.all] <;> omega

end Range

namespace Team

/-- `metric` within `want` once partner's `known` share is taken off. -/
def less (metric : Metric) (want : Range) (known : Nat) : Constraint :=
  let r := want.shift (-(known : Int))
  if r.min.isNone && r.max.isNone then .any else .ofTerm { bounds := [⟨metric, r⟩] }

/-- `less` holds for a hand exactly when its value plus partner's share is in
range. -/
theorem holds_less (metric : Metric) (want : Range) (known : Nat) (c : HandClass) :
    (less metric want known).holds c = want.contains (metric.measure c + known) := by
  simp only [less]
  split
  · rename_i h
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    obtain ⟨hmin, hmax⟩ := h
    obtain ⟨lo, hi⟩ := want
    simp only [Range.shift, Option.map_eq_none_iff] at hmin hmax
    subst hmax
    simp only [Constraint.holds_any, Range.contains, Option.all_none, Bool.and_true]
    cases lo with
    | none => rfl
    | some l =>
      simp only [Option.bind_some] at hmin
      split at hmin
      · rename_i hle
        simp only [Option.all_some]
        exact (decide_eq_true (by push_cast; omega)).symm
      · cases hmin
  · simp [Constraint.ofTerm, Constraint.holds, Term.holds, Bound.holds, Range.contains_shift]

/-- A range of counts or HCP, its floor dropped at zero. -/
def openRange (lo hi : Nat) : Range := ⟨if lo == 0 then none else some lo, some hi⟩

/-- Consecutive counts as ranges, open at none and at all four: `[2, 3, 4]` is
`2+`, `[4]` is `4`. -/
def runs (counts : List Nat) : List Range :=
  let spans := counts.foldl (init := ([] : List (Nat × Nat))) fun acc n =>
    match acc.getLast? with
    | some (lo, hi) => if hi + 1 == n then acc.dropLast ++ [(lo, n)] else acc ++ [(n, n)]
    | none => [(n, n)]
  spans.map fun (lo, hi) =>
    if lo == hi then ⟨some lo, some hi⟩
    else ⟨if lo == 0 then none else some lo, if hi == perRank then none else some hi⟩

/-- Does the partnership's count land in `want`, whichever holding partner can
have opposite `aces`, `kings` and `qj` HCP of queens and jacks? None when
partner can hold nothing opposite it. -/
def verdict (p : Bounds) (countsAces : Bool) (want : Range) (aces kings qj : Nat) :
    Option Bool :=
  let totals := p.qjFloors.filterMap fun f =>
    if aces + f.aces ≤ perRank && kings + f.kings ≤ perRank && qj + f.qj ≤ qjHcp then
      some (if countsAces then aces + f.aces else kings + f.kings)
    else none
  if totals.isEmpty then none else some (totals.all want.contains)

/-- `team-aces` (`countsAces`) or `team-kings` as a constraint on this hand: for
each count of its own, the count alone where that decides it, else the HCP
range that does. -/
def count (p : Bounds) (countsAces : Bool) (want : Range) : Constraint :=
  let which : Metric := if countsAces then .aces else .kings
  let other : Metric := if countsAces then .kings else .aces
  let split (own oth : Nat) : Nat × Nat := if countsAces then (own, oth) else (oth, own)
  let hcpOf (own oth qj : Nat) : Nat :=
    let (a, k) := split own oth
    Rank.ace.hcp * a + Rank.king.hcp * k + qj
  let exactly (m : Metric) (n : Nat) : Bound := ⟨m, ⟨some n, some n⟩⟩
  let counts := List.range (perRank + 1)
  let qjs := List.range (qjHcp + 1)
  -- For each count of its own: qualifies whatever else it holds (pure), never
  -- dealt here (never), or the terms that say which of its holdings qualify.
  let (pure, never, splitTerms) := counts.foldl (init := ([], [], ([] : List Term)))
    fun (pure, never, terms) own =>
      let cells := counts.flatMap fun oth => qjs.map fun qj =>
        let (a, k) := split own oth
        (oth, qj, verdict p countsAces want a k qj)
      let yes := cells.filterMap fun (oth, qj, v) => if v == some true then some (oth, qj) else none
      let no := cells.filterMap fun (oth, qj, v) => if v == some false then some (oth, qj) else none
      if yes.isEmpty && no.isEmpty then (pure, never ++ [own], terms)
      else if no.isEmpty then (pure ++ [own], never, terms)
      else if yes.isEmpty then (pure, never, terms)
      else
        let yh := yes.map fun (oth, qj) => hcpOf own oth qj
        let lo := yh.foldl Min.min yh.head!
        let hi := yh.foldl Max.max yh.head!
        if !(no.any fun (oth, qj) => lo ≤ hcpOf own oth qj && hcpOf own oth qj ≤ hi) then
          (pure, never, terms ++ [{ bounds := [⟨.hcp, openRange lo hi⟩, exactly which own] }])
        else
          -- One HCP bound per count of the other honour, in order of first use.
          let (byHcp, extra) := counts.foldl (init := (([] : List (Option Range × List Nat)), ([] : List Term)))
            fun (byHcp, extra) oth =>
              let y := qjs.filterMap fun qj =>
                if verdict p countsAces want (split own oth).1 (split own oth).2 qj == some true
                then some (hcpOf own oth qj) else none
              let n := qjs.filterMap fun qj =>
                if verdict p countsAces want (split own oth).1 (split own oth).2 qj == some false
                then some (hcpOf own oth qj) else none
              let add (key : Option Range) :=
                if byHcp.any (·.1 == key) then
                  byHcp.map fun (k, os) => if k == key then (k, os ++ [oth]) else (k, os)
                else byHcp ++ [(key, [oth])]
              if y.isEmpty then (byHcp, extra)
              else if n.isEmpty then (add none, extra)
              else
                let ylo := y.foldl Min.min y.head!
                let yhi := y.foldl Max.max y.head!
                if !(n.any fun h => ylo ≤ h && h ≤ yhi) then (add (some (openRange ylo yhi)), extra)
                else (byHcp, extra ++ y.map fun h =>
                  { bounds := [⟨.hcp, ⟨some h, some h⟩⟩, exactly which own, exactly other oth] })
          let grouped := byHcp.flatMap fun (rng, others) => (runs others).map fun run =>
            match rng with
            | none => ({ bounds := [exactly which own, ⟨other, run⟩] } : Term)
            | some r => { bounds := [⟨.hcp, r⟩, exactly which own, ⟨other, run⟩] }
          (pure, never, terms ++ extra ++ grouped)
  -- A count never dealt here only joins a neighbouring run, where it shortens
  -- the bound; on its own it is left out.
  let up := never.foldl (init := pure) fun j n => if j.contains (n - 1) && n > 0 then j ++ [n] else j
  let joined := never.reverse.foldl (init := up) fun j n => if j.contains (n + 1) then j ++ [n] else j
  let sorted := counts.filter joined.contains
  let terms := (runs sorted).map (fun r => ({ bounds := [⟨which, r⟩] } : Term)) ++ splitTerms
  if terms.isEmpty then .never else ⟨terms⟩

def resolve (p : Bounds) (want : Range) : Total → Constraint
  | .length s => less (.length s) want (p.minLength.get s)
  | .hcp r => less .hcp want (r.of p.hcp)
  | .sp t r =>
    let sp := p.sp.get t
    let spread := if p.hcp.hi - p.hcp.lo < sp.hi - sp.lo then p.hcp else sp
    less (.supportPoints t) want (r.of spread)
  | .aces => count p true want
  | .kings => count p false want

/-- The verdict on class `c` for `team-aces` (`countsAces`) or `team-kings`:
none when partner can hold nothing opposite it. -/
def verdictOf (p : Bounds) (countsAces : Bool) (want : Range) (c : HandClass) : Option Bool :=
  verdict p countsAces want c.aces c.kings c.queensJacks

/-- Does the resolved count agree with the partnership's count for every class
partner can hold something opposite? -/
def countAgrees (p : Bounds) (countsAces : Bool) (want : Range) : Bool :=
  let k := count p countsAces want
  HandClass.all.all fun c => (verdictOf p countsAces want c).all (k.holds c == ·)

theorem countAgrees_spec {p : Bounds} {countsAces : Bool} {want : Range}
    (h : countAgrees p countsAces want = true) {c : HandClass} (hc : c ∈ HandClass.all)
    {b : Bool} (hv : verdictOf p countsAces want c = some b) :
    (count p countsAces want).holds c = b := by
  unfold countAgrees at h
  have := (Array.all_eq_true_iff_forall_mem.mp h) c hc
  rw [hv] at this
  simpa using this

theorem holds_resolve_length (p : Bounds) (want : Range) (s : Suit) (c : HandClass) :
    (resolve p want (.length s)).holds c = want.contains (c.length s + p.minLength.get s) :=
  holds_less _ _ _ c

theorem holds_resolve_hcp (p : Bounds) (want : Range) (r : Reading) (c : HandClass) :
    (resolve p want (.hcp r)).holds c = want.contains (c.hcp + r.of p.hcp) :=
  holds_less _ _ _ c

end Team

end Bid
