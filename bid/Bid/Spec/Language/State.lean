import Bid.Spec.Language.Force
import Bid.Spec.Hands.Set

/-!
The state of an auction, as the system's rules see it: a fold over the calls.
`State.start dealer` is the state before the first call; `s.step call e` is the
state after the seat to call makes `call`, with `e` what that call's rule does.

The state holds no list of calls. Everything a guard can read is a field here,
kept up to date by `step`.
-/

namespace Bid

/-- A rule's tag, `weak-two`; empty for a rule with none. -/
abbrev Tag := String

/-- What a call does besides being made: the hands it shows, the force and
question it leaves, the suit it agrees or shows, the flags it sets, its tag. -/
structure Effects where
  shows : Nat
  force : Force := .none
  asking : Option String := none
  agree : Option Suit := none
  showsSuit : Option Suit := none
  sets : List String := []
  tag : Tag := ""

/-- What the state keeps about one seat. -/
structure SeatFacts where
  shown : Nat
  calls : Nat := 0
  acted : Bool := false
  lastCall : Option Call := none
  lastBid : Option (Bid × Tag) := none
  sinceOpening : Nat := 0
  sincePartnerEntered : Option Nat := none
  competed : Nat := 0
  partnerActedSince : Bool := false
  partnerBidSince : Bool := false
  partnerBidSinceCall : Bool := false
  ranFromDouble : Bool := false

/-- What the state keeps about one side. -/
structure SideFacts where
  fit : Option Suit := none
  suits : List Suit := []
  force : Force := .none
  asking : Option String := none
  lastBid : Option Bid := none
  firstActor : Option Seat := none

structure State where
  seat : Seat
  seats : BySeat SeatFacts
  sides : BySide SideFacts
  opening : Option (Seat × Bid × Tag) := none
  standing : Option (Bid × Seat) := none
  doubled : Doubled := .undoubled
  trailingPasses : Nat := 0
  depth : Nat := 0
  /-- The last two calls other than pass, most recent first, with their seats. -/
  lastActions : List (Seat × Call) := []
  flags : List String := []
  /-- Passes before anyone opened. The state after them is the start again,
  for the next seat; four pass the hand out. -/
  leadingPasses : Nat := 0

namespace State

def start (dealer : Seat) : State :=
  ⟨dealer, BySeat.all { shown := Mask.full }, BySide.all {}, none, none, .undoubled, 0, 0, [], [], 0⟩

def facts (s : State) (seat : Seat) : SeatFacts := s.seats.get seat
def sideFacts (s : State) (side : Side) : SideFacts := s.sides.get side

/-- `SeatField.range`: the width of the HCP of the classes `seat` has shown,
or with a suit its side agreed, the narrower of that and the width of their
support points; none for no class. -/
def range (s : State) (seat : Seat) : Option Nat := do
  let m := (s.facts seat).shown
  let lo ← (Mask.valuesIn .hcp m).min?
  let hi ← (Mask.valuesIn .hcp m).max?
  match (s.sideFacts seat.side).fit with
  | none => pure (hi - lo)
  | some t =>
    let slo ← (Mask.valuesIn (.supportPoints t) m).min?
    let shi ← (Mask.valuesIn (.supportPoints t) m).max?
    pure (Min.min (hi - lo) (shi - slo))

/-- Was a bid by `seat` just now a run from a double: the last two calls other
than pass are its own side's bid, then the other side's double of it? -/
def runsFromDouble (s : State) (seat : Seat) : Bool :=
  match s.lastActions with
  | (d, .double) :: (b, .bid _) :: _ => d.side != seat.side && b.side == seat.side
  | _ => false

/-- What the caller's own facts become. -/
def stepCaller (s : State) (call : Call) (e : Effects) (f : SeatFacts) : SeatFacts :=
  let seat := s.seat
  let theirFirst := (s.sideFacts seat.side.other).firstActor.isSome
  { shown := f.shown &&& e.shows
    calls := f.calls + 1
    acted := f.acted || call.acts
    lastCall := some call
    lastBid := match call with
      | .bid b => some (b, e.tag)
      | _ => f.lastBid
    sinceOpening := if s.opening.isSome then f.sinceOpening + 1 else f.sinceOpening
    sincePartnerEntered := f.sincePartnerEntered.map (· + 1)
    competed := if theirFirst && call.acts then f.competed + 1 else f.competed
    partnerActedSince := if call.acts then false else f.partnerActedSince
    partnerBidSince := if call.acts then false else f.partnerBidSince
    partnerBidSinceCall := false
    ranFromDouble := match call with
      | .bid _ => s.runsFromDouble seat
      | _ => f.ranFromDouble }

/-- Whether a call is a bid or a double: how a seat comes into the auction. -/
def enters : Call → Bool
  | .bid _ | .double => true
  | _ => false

/-- What the caller's partner's facts become. -/
def stepPartner (call : Call) (f : SeatFacts) : SeatFacts :=
  { f with
    sincePartnerEntered :=
      if enters call && f.sincePartnerEntered.isNone then some 0 else f.sincePartnerEntered
    partnerActedSince := f.partnerActedSince || (call.acts && f.acted)
    partnerBidSince := f.partnerBidSince || (call.isBid && f.acted)
    partnerBidSinceCall := f.partnerBidSinceCall || (call.isBid && f.calls > 0) }

/-- What the caller's own side's facts become. -/
def stepOwnSide (seat : Seat) (call : Call) (e : Effects) (f : SideFacts) : SideFacts :=
  { fit := e.agree.or f.fit
    suits := match e.showsSuit with
      | some t => if f.suits.contains t then f.suits else f.suits ++ [t]
      | none => f.suits
    force := Force.carry f.force call e.force e.asking.isSome
    asking := e.asking
    lastBid := match call with
      | .bid b => some b
      | _ => f.lastBid
    firstActor := if f.firstActor.isNone && call.acts then some seat else f.firstActor }

/-- What the other side's facts become: a bid ends its force, unless a game
force, and its question. -/
def stepOtherSide (call : Call) (f : SideFacts) : SideFacts :=
  if call.isBid then { f with force := f.force.overBid, asking := none } else f

def step (s : State) (call : Call) (e : Effects) : State :=
  let seat := s.seat
  { seat := seat.lho
    seats := (s.seats.modify seat (s.stepCaller call e)).modify seat.partner (stepPartner call)
    sides := (s.sides.modify seat.side (stepOwnSide seat call e)).modify seat.side.other
      (stepOtherSide call)
    opening := match s.opening, call with
      | none, .bid b => some (seat, b, e.tag)
      | o, _ => o
    standing := match call with
      | .bid b => some (b, seat)
      | _ => s.standing
    doubled := match call with
      | .bid _ => .undoubled
      | .double => .doubled
      | .redouble => .redoubled
      | .pass => s.doubled
    trailingPasses := if call.acts then 0 else s.trailingPasses + 1
    depth := s.depth + 1
    lastActions := if call.acts then ((seat, call) :: s.lastActions).take 2 else s.lastActions
    flags := e.sets.foldl (fun fs x => if fs.contains x then fs else fs ++ [x]) s.flags
    leadingPasses := s.leadingPasses }

/-- The auction is over: three passes after a call other than pass, or four
from the start. -/
def finished (s : State) : Bool :=
  (s.trailingPasses ≥ 3 && s.standing.isSome) || (s.depth == 4 && s.trailingPasses == 4) ||
    s.leadingPasses ≥ 4

def legal (s : State) (c : Call) : Bool :=
  !s.finished &&
    match c, s.standing with
    | .pass, _ => true
    | .bid _, none => true
    | .bid b, some (t, _) => b.rank > t.rank
    | _, none => false
    | .double, some (_, by_) => by_.side != s.seat.side && s.doubled == .undoubled
    | .redouble, some (_, by_) => by_.side == s.seat.side && s.doubled == .doubled

theorem seat_step (s : State) (c : Call) (e : Effects) : (s.step c e).seat = s.seat.lho := rfl

theorem depth_step (s : State) (c : Call) (e : Effects) : (s.step c e).depth = s.depth + 1 := rfl

/-- A seat's shown hands only narrow: after its call they are what it had shown
and what the call shows. -/
theorem shown_step (s : State) (c : Call) (e : Effects) :
    ((s.step c e).facts s.seat).shown = (s.facts s.seat).shown &&& e.shows := by
  have : s.seat ≠ s.seat.partner := by cases s.seat <;> decide
  simp [step, facts, BySeat.modify, BySeat.get_set_other _ _ this, stepCaller]

end State

end Bid
