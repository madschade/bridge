import Bid.Hands.Bounds
import Bid.Spec.Hands.Total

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

def Reading.of : Reading → Spread → Nat
  | .least, s => s.lo
  | .most, s => s.hi
  | .middle, s => s.mid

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

/-- The honour `team-aces` (`ca`) or `team-kings` counts. -/
def whichOf (ca : Bool) : Metric := if ca then .aces else .kings
/-- The other honour. -/
def otherOf (ca : Bool) : Metric := if ca then .kings else .aces
/-- Aces and kings from counts of the honour counted and the other. -/
def splitOf (ca : Bool) (own oth : Nat) : Nat × Nat := if ca then (own, oth) else (oth, own)
/-- The HCP of a holding of these honours and `qj` in queens and jacks. -/
def hcpAt (ca : Bool) (own oth qj : Nat) : Nat :=
  let (a, k) := splitOf ca own oth
  Rank.ace.hcp * a + Rank.king.hcp * k + qj
/-- `m` exactly `n`. -/
def exactly (m : Metric) (n : Nat) : Bound := ⟨m, ⟨some n, some n⟩⟩

/-- For a count `own` of its honour, each holding of the other and of queens
and jacks, with its verdict. -/
def cellsAt (p : Bounds) (ca : Bool) (want : Range) (own : Nat) : List (Nat × Nat × Option Bool) :=
  (List.range (perRank + 1)).flatMap fun oth => (List.range (qjHcp + 1)).map fun qj =>
    let (a, k) := splitOf ca own oth
    (oth, qj, verdict p ca want a k qj)

/-- The HCP of the holdings with counts `own` and `oth` of the two honours that
qualify. -/
def yOf (p : Bounds) (ca : Bool) (want : Range) (own oth : Nat) : List Nat :=
  (List.range (qjHcp + 1)).filterMap fun qj =>
    if verdict p ca want (splitOf ca own oth).1 (splitOf ca own oth).2 qj == some true
    then some (hcpAt ca own oth qj) else none

/-- The HCP of those holdings that do not qualify. -/
def nOf (p : Bounds) (ca : Bool) (want : Range) (own oth : Nat) : List Nat :=
  (List.range (qjHcp + 1)).filterMap fun qj =>
    if verdict p ca want (splitOf ca own oth).1 (splitOf ca own oth).2 qj == some false
    then some (hcpAt ca own oth qj) else none

/-- `oth` added to the group of HCP bound `key`, a new group at the end if none
has it. -/
def addTo (byHcp : List (Option Range × List Nat)) (key : Option Range) (oth : Nat) :
    List (Option Range × List Nat) :=
  if byHcp.any (·.1 == key) then
    byHcp.map fun (k, os) => if k == key then (k, os ++ [oth]) else (k, os)
  else byHcp ++ [(key, [oth])]

/-- `count`'s pass over the counts of the other honour, for count `own` of its
own: one HCP bound per count of the other honour, in order of first use. -/
def othStep (p : Bounds) (ca : Bool) (want : Range) (own : Nat)
    (acc : List (Option Range × List Nat) × List Term) (oth : Nat) : List (Option Range × List Nat) × List Term :=
  match acc with
  | (byHcp, extra) =>
    let y := yOf p ca want own oth
    let n := nOf p ca want own oth
    if y.isEmpty then (byHcp, extra)
    else if n.isEmpty then (addTo byHcp none oth, extra)
    else
      let ylo := y.foldl Min.min y.head!
      let yhi := y.foldl Max.max y.head!
      if !(n.any fun h => ylo ≤ h && h ≤ yhi) then (addTo byHcp (some (openRange ylo yhi)) oth, extra)
      else (byHcp, extra ++ y.map fun h =>
        { bounds := [⟨.hcp, ⟨some h, some h⟩⟩, exactly (whichOf ca) own, exactly (otherOf ca) oth] })

/-- The holdings `count` finds qualify, for count `own` of its honour. -/
def yesAt (p : Bounds) (ca : Bool) (want : Range) (own : Nat) : List (Nat × Nat) :=
  (cellsAt p ca want own).filterMap fun (oth, qj, v) => if v == some true then some (oth, qj) else none

/-- The holdings `count` finds do not qualify, for count `own` of its honour. -/
def noAt (p : Bounds) (ca : Bool) (want : Range) (own : Nat) : List (Nat × Nat) :=
  (cellsAt p ca want own).filterMap fun (oth, qj, v) => if v == some false then some (oth, qj) else none

/-- The terms of a group of counts `g.2` of the other honour that share HCP
bound `g.1`, for count `own` of the honour counted: one per run of counts. -/
def groupTerms (ca : Bool) (own : Nat) (g : Option Range × List Nat) : List Term :=
  (runs g.2).map fun run =>
    match g.1 with
    | none => { bounds := [exactly (whichOf ca) own, ⟨otherOf ca, run⟩] }
    | some r => { bounds := [⟨.hcp, r⟩, exactly (whichOf ca) own, ⟨otherOf ca, run⟩] }

/-- The terms that say which holdings with count `own` of its honour qualify,
where some do and some do not. -/
def termsAt (p : Bounds) (ca : Bool) (want : Range) (own : Nat) : List Term :=
  let yes := yesAt p ca want own
  let no := noAt p ca want own
  if yes.isEmpty || no.isEmpty then [] else
    let yh := yes.map fun (oth, qj) => hcpAt ca own oth qj
    let lo := yh.foldl Min.min yh.head!
    let hi := yh.foldl Max.max yh.head!
    if !(no.any fun (oth, qj) => lo ≤ hcpAt ca own oth qj && hcpAt ca own oth qj ≤ hi) then
      [{ bounds := [⟨.hcp, openRange lo hi⟩, exactly (whichOf ca) own] }]
    else
      let (byHcp, extra) := (List.range (perRank + 1)).foldl (othStep p ca want own) ([], [])
      extra ++ byHcp.flatMap (groupTerms ca own)

/-- `count`'s pass over the counts of its honour: each qualifies whatever else
it holds (pure), is never dealt here (never), or adds the terms that say which
of its holdings qualify. -/
def countStep (p : Bounds) (ca : Bool) (want : Range) (acc : List Nat × List Nat × List Term) (own : Nat) :
    List Nat × List Nat × List Term :=
  match acc with
  | (pure, never, terms) =>
    let yes := yesAt p ca want own
    let no := noAt p ca want own
    if yes.isEmpty && no.isEmpty then (pure, never ++ [own], terms)
    else if no.isEmpty then (pure ++ [own], never, terms)
    else (pure, never, terms ++ termsAt p ca want own)

/-- `team-aces` (`countsAces`) or `team-kings` as a constraint on this hand: for
each count of its own, the count alone where that decides it, else the HCP
range that does. -/
def count (p : Bounds) (countsAces : Bool) (want : Range) : Constraint :=
  let (pure, never, splitTerms) := (List.range (perRank + 1)).foldl (countStep p countsAces want) ([], [], [])
  -- A count never dealt here only joins a neighbouring run, where it shortens
  -- the bound; on its own it is left out.
  let up := never.foldl (init := pure) fun j n => if j.contains (n - 1) && n > 0 then j ++ [n] else j
  let joined := never.reverse.foldl (init := up) fun j n => if j.contains (n + 1) then j ++ [n] else j
  let sorted := (List.range (perRank + 1)).filter joined.contains
  let terms := (runs sorted).map (fun r => ({ bounds := [⟨whichOf countsAces, r⟩] } : Term)) ++ splitTerms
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

theorem holds_resolve_length (p : Bounds) (want : Range) (s : Suit) (c : HandClass) :
    (resolve p want (.length s)).holds c = want.contains (c.length s + p.minLength.get s) :=
  holds_less _ _ _ c

theorem holds_resolve_hcp (p : Bounds) (want : Range) (r : Reading) (c : HandClass) :
    (resolve p want (.hcp r)).holds c = want.contains (c.hcp + r.of p.hcp) :=
  holds_less _ _ _ c

/-- `team-sp`: support points in the trump suit, plus partner's strength read
from whichever of partner's HCP and support points has the narrower spread. -/
theorem holds_resolve_sp (p : Bounds) (want : Range) (t : Suit) (r : Reading) (c : HandClass) :
    (resolve p want (.sp t r)).holds c =
      want.contains (c.supportPoints t +
        r.of (if p.hcp.hi - p.hcp.lo < (p.sp.get t).hi - (p.sp.get t).lo then p.hcp else p.sp.get t)) :=
  holds_less _ _ _ c

end Team

end Bid
