import Bid.Spec.Language.Rule

/-!
# What a system means

In: a system, the calls of an auction, and a hand. Out: the call the system
makes with the hand after those calls (`bid`), none where it has none.

Written to be read, not run. A set of hands is a set of hand classes, class
`i` being `HandClass.all[i]`, written as a mask: class `i` is in mask `m` when
bit `i` is set. Everything read off a set is read class by class, from the
list of classes in it (`Mask.classesIn`, `Mask.valuesIn`).

What a guard reads, the state and how a call changes it (`Language/State`,
`Language/Guard`), and rules, the situations that apply, which offer a hand
takes and what a call shows (`Language/Rule`) are defined in `Spec`. What is
here works out, from them, what the seat to call can be dealt, what partner
is known to hold, the calls offered, the hands each shows, and the state after
each call. `Core`'s `System.advance`, `offersAt` and `shownBy`, which `bidc`
runs, are proved to be these (`Bid/Core/SystemLemmas.lean`).
-/

namespace Bid.Spec

open Bid Bid.Mask Bid.System

/-! ## Sets of hands -/

/-- The mask of the classes `f` holds of, by place: each one's bit set. -/
def setMask (f : Nat → Bool) : Nat :=
  ((List.range HandClass.all.size).filter f).foldl (fun m i => m ||| 2 ^ i) 0

/-- The least of `metric` among the classes in `m`; 0 for none. -/
def least (m : Nat) (metric : Metric) : Nat := ((valuesIn metric m).min?).getD 0

/-- The spread of some values: the least, the greatest, and the first value at
which at least half of them have been counted. None for none. -/
def spreadOf (vs : List Nat) : Option Spread := do
  let lo ← vs.min?
  let hi ← vs.max?
  let mid := ((List.range (hi + 1)).find? fun v => 2 * (vs.filter (· ≤ v)).length ≥ vs.length).getD hi
  pure ⟨lo, hi, mid⟩

/-- What the classes in `m` are known to hold; none for no class. -/
def boundsOf (m : Nat) : Option Bounds := do
  let hcp ← spreadOf (valuesIn .hcp m)
  pure
    { hcp
      minLength := BySuit.ofFn fun s => ((valuesIn (.length s) m).min?).getD 0
      sp := BySuit.ofFn fun s => (spreadOf (valuesIn (.supportPoints s) m)).getD ⟨0, 0, 0⟩
      qjFloors := qjFloorsOf m }

/-! ## What the seats can hold -/

/-- What the seats `others` have shown, at the least, of `metric`, summed. -/
def floor (s : State) (others : List Seat) (metric : Metric) : Nat :=
  (others.map fun o => least (s.facts o).shown metric).sum

/-- Can the seat to call at `s` be dealt class `i`: it is among those its calls
have shown, and holds no more HCP, aces or kings than the other three seats'
shown hands, at their least, leave. -/
def dealable (s : State) (i : Nat) : Bool :=
  let others := [s.seat.lho, s.seat.partner, s.seat.rho]
  (s.facts s.seat).shown.testBit i && HandClass.all[i]?.any fun c =>
    c.hcp ≤ Strength.deckHcp - floor s others .hcp && c.aces ≤ perRank - floor s others .aces &&
      c.kings ≤ perRank - floor s others .kings

/-- Can partner of the seat to call hold class `i`: it is among those partner
has shown, with no more HCP than the other three seats' shown hands, at their
least, leave; any partner has shown if that leaves none. -/
def partnerHolds (s : State) (i : Nat) : Bool :=
  let shown := (s.facts s.seat.partner).shown
  let capped (j : Nat) : Bool := shown.testBit j && (HandClass.all[j]?.any fun c =>
    decide ((c.hcp : Int) ≤ Strength.deckHcp - floor s [s.seat, s.seat.lho, s.seat.rho] .hcp))
  if (List.range HandClass.all.size).any capped then capped i
  else shown.testBit i && decide (i < HandClass.all.size)

/-- What partner of the seat to call is known to hold. -/
def partnerBounds (s : State) : Bounds := (boundsOf (setMask (partnerHolds s))).getD default

/-! ## The calls offered -/

/-- The offers of one tier's rules, `tier`, added to `acc`, given the calls
earlier tiers took. A rule offers its call where its guard holds, the call is
legal, no earlier tier took it, no earlier rule of the tier offers it, its
needs can be read with the suit the side agreed, and some class the seat can be
dealt meets them; the tier's first bare `else` is its catch-all, whatever it
meets. -/
def tierOffers (s : State) (partner : Bounds) (dealable : Nat → Bool) (tier : Nat) (taken : List Call) :
    List Rule → Offers → Offers
  | [], acc => acc
  | r :: rs, acc =>
    let acc := match r.call.at s with
      | none => acc
      | some c =>
        if !(r.guard.eval s && s.legal c) || taken.contains c ||
            (acc.offers ++ acc.catchAll.toList).any (·.call == c) then acc
        else match r.needs (s.sideFacts s.seat.side).fit with
          | none => acc
          | some n =>
            let needs := n.resolve (Thunk.pure partner)
            if r.catchAll then
              if acc.catchAll.isNone then { acc with catchAll := some (Offer.make r c tier needs) } else acc
            else if (List.range HandClass.all.size).any fun i =>
                dealable i && (HandClass.all[i]?.map needs.holds).getD false then
              { acc with offers := acc.offers ++ [Offer.make r c tier needs] }
            else acc
    tierOffers s partner dealable tier taken rs acc

/-- Tier `x`'s offers added to `acc`, the offers so far, the calls they take,
and the tier's number: it sees the calls the tiers before it took, the first
catch-all's among them, and its catch-all is kept only if none came before. -/
def addTier (s : State) (acc : Offers × List Call × Nat) (x : Situation) : Offers × List Call × Nat :=
  let (out, taken, tier) := acc
  let o := tierOffers s (partnerBounds s) (dealable s) tier taken x.rules {}
  let catchAll := out.catchAll.or o.catchAll
  ({ out with offers := out.offers ++ o.offers, catchAll },
    taken ++ o.offers.map (·.call) ++ (catchAll.map (·.call)).toList, tier + 1)

/-- The offers at `s`: every tier's (`System.tiers`) in turn (`addTier`); the
first catch-all kept, confined to the first tier's domain. -/
def offers (sys : System) (s : State) : Offers :=
  let ts := sys.tiers s
  let out := (ts.foldl (addTier s) ({}, [], 0)).1
  { out with domain := (ts.head?.map (·.domain)).getD .any }

/-! ## The state after each call -/

/-- The classes that show `call` at `s`: those that take it (`showsAt`). Where
an offer asks where honours are, only classes the seat can be dealt; elsewhere
every class whose best offer is the call, and the catch-all's classes only
where the seat can be dealt them. -/
def shows (sys : System) (s : State) (call : Call) : Nat :=
  setMask fun i => showsAt (offers sys s) (dealable s i) call i

/-- The state after `call` at `s`: with what the rule that offers it does and
the classes it shows, a call no rule offers showing any. Passes before anyone
opened leave the start, for the next seat. -/
def advance (sys : System) (s : State) (call : Call) : State :=
  if call == .pass && s.standing.isNone then
    { State.start s.seat.lho with leadingPasses := s.leadingPasses + 1 }
  else advanceIn (offers sys s) (shows sys s) s call

/-- The state after `calls`, North dealing, the passes before the first call
other than pass left out. -/
def replay (sys : System) (calls : List Call) : State :=
  (calls.dropWhile (· == .pass)).foldl (advance sys) (State.start .north)

/-! ## The call a hand makes -/

/-- Which of the ace, king and queen each suit of the hand holds. -/
def placement (h : Hand) : Placement :=
  BySuit.ofFn fun s =>
    (if h.holds ⟨s, .ace⟩ then Held.ace else 0) + (if h.holds ⟨s, .king⟩ then Held.king else 0) +
      (if h.holds ⟨s, .queen⟩ then Held.queen else 0)

/-- The call the system makes with `h` after `calls`: the best offer there `h`
meets (`best`, `Offer.beats`), else the catch-all; none where there is
neither. -/
def bid (sys : System) (calls : List Call) (h : Hand) : Option Call :=
  (pickAny (offers sys (replay sys calls)) h.toClass (placement h)).map (·.call)

end Bid.Spec
