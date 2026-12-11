import Bid.Core.State

/-!
Guards: what a situation or a rule's `if` tests about the state. A guard reads
the state's fields, relative to the seat to call, and compares them:
`opening.seat = partner, opening.bid in 1-major, opening.bid.strain = H`.

`Guard.eval s g` says whether `g` holds at `s`. A field with no value (no
opening yet) makes every comparison on it fail.

A guard has no variables. A `.bid` guard that binds one (`as M`) becomes one
core guard for each value it can take, with the binding written as `=`.
-/

namespace Bid

/-- A seat, from the seat to call. -/
inductive Who where
  | me | partner | lho | rho
  deriving DecidableEq, Repr, Hashable

def Who.at (s : Seat) : Who → Seat
  | .me => s | .partner => s.partner | .lho => s.lho | .rho => s.rho

/-- A side, from the seat to call. -/
inductive Team where
  | us | them
  deriving DecidableEq, Repr, Hashable

def Team.at (s : Seat) : Team → Side
  | .us => s.side | .them => s.side.other

inductive Value where
  | nat (n : Nat)
  | bool (b : Bool)
  | seat (s : Seat)
  | bid (b : Bid) (tag : Tag)
  | strain (t : Strain)
  | call (c : Call)
  | force (f : Force)
  | name (s : String)
  | strains (l : List Strain)
  | names (l : List String)
  | doubled (d : Doubled)
  deriving DecidableEq, Repr, Hashable

inductive SeatField where
  | calls | acted | lastCall | lastBid | sinceOpening | sincePartnerEntered | competed
  | partnerActedSince | partnerBidSince | partnerBidSinceCall | ranFromDouble
  /-- The width of the seat's shown HCP range, or with a suit agreed, the
  narrower of that and its support-point range. -/
  | range
  deriving DecidableEq, Repr, Hashable

inductive SideField where
  | fit | suits | force | asking | lastBid | firstActor | acted
  deriving DecidableEq, Repr, Hashable

inductive Field where
  | seat (w : Who) (f : SeatField)
  | side (t : Team) (f : SideField)
  | openingSeat | openingBid
  | standingSeat | standingBid
  /-- The level of the standing bid; 0 before any bid. -/
  | standingLevel
  | doubled | trailingPasses | depth | flags
  deriving DecidableEq, Repr, Hashable

/-- A part of a value: `.strain` of a bid. -/
inductive Part where
  | strain | level | gameLevel | tag | count | last
  deriving DecidableEq, Repr, Hashable

inductive Expr where
  | field (f : Field)
  | part (e : Expr) (p : Part)
  | lit (v : Value)
  | who (w : Who)
  deriving DecidableEq, Hashable, Repr

/-- A kind of call, by the levels and strains it can have; an empty list
allows any. `any` is every call, passes and doubles included. -/
inductive CallClass where
  | any
  | bids (levels : List Nat) (strains : List Strain)
  deriving DecidableEq, Repr, Hashable

/-- What `in` tests a value against. -/
inductive Among where
  | cls (c : CallClass)
  | tag (t : Tag)
  | team (t : Team)
  | strains (l : List Strain)
  | expr (e : Expr)
  deriving DecidableEq, Hashable, Repr

inductive Cmp where
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Repr, Hashable

inductive Guard where
  | yes
  | and (g h : Guard)
  | or (g h : Guard)
  | not (g : Guard)
  /-- A field that is true, or has a value. -/
  | holds (e : Expr)
  | cmp (op : Cmp) (a b : Expr)
  | mem (e : Expr) (among : Among)
  deriving DecidableEq, Hashable, Repr

namespace State

/-- See `SeatField.range`. -/
def range (s : State) (seat : Seat) : Option Nat := do
  let shown := (s.facts seat).shown
  let (lo, hi) ← Mask.spread shown .hcp
  let width := hi - lo
  match (s.sideFacts seat.side).fit with
  | none => pure width
  | some t =>
    let (slo, shi) ← Mask.spread shown (.supportPoints t)
    pure (Min.min width (shi - slo))

def readSeat (s : State) (seat : Seat) : SeatField → Option Value
  | .calls => some (.nat (s.facts seat).calls)
  | .acted => some (.bool (s.facts seat).acted)
  | .lastCall => (s.facts seat).lastCall.map .call
  | .lastBid => (s.facts seat).lastBid.map fun (b, t) => .bid b t
  | .sinceOpening => some (.nat (s.facts seat).sinceOpening)
  | .sincePartnerEntered => (s.facts seat).sincePartnerEntered.map .nat
  | .competed => some (.nat (s.facts seat).competed)
  | .partnerActedSince => some (.bool (s.facts seat).partnerActedSince)
  | .partnerBidSince => some (.bool (s.facts seat).partnerBidSince)
  | .partnerBidSinceCall => some (.bool (s.facts seat).partnerBidSinceCall)
  | .ranFromDouble => some (.bool (s.facts seat).ranFromDouble)
  | .range => (s.range seat).map .nat

def readSide (s : State) (side : Side) : SideField → Option Value
  | .fit => (s.sideFacts side).fit.map (.strain ∘ .suit)
  | .suits => some (.strains ((s.sideFacts side).suits.map .suit))
  | .force => some (.force (s.sideFacts side).force)
  | .asking => (s.sideFacts side).asking.map .name
  | .lastBid => (s.sideFacts side).lastBid.map (.bid · "")
  | .firstActor => (s.sideFacts side).firstActor.map .seat
  | .acted => some (.bool (s.sideFacts side).firstActor.isSome)

def read (s : State) : Field → Option Value
  | .seat w f => s.readSeat (w.at s.seat) f
  | .side t f => s.readSide (t.at s.seat) f
  | .openingSeat => s.opening.map fun (seat, _, _) => .seat seat
  | .openingBid => s.opening.map fun (_, b, t) => .bid b t
  | .standingSeat => s.standing.map fun (_, seat) => .seat seat
  | .standingBid => s.standing.map fun (b, _) => .bid b ""
  | .standingLevel => some (.nat ((s.standing.map (·.1.level)).getD 0))
  | .doubled => some (.doubled s.doubled)
  | .trailingPasses => some (.nat s.trailingPasses)
  | .depth => some (.nat s.depth)
  | .flags => some (.names s.flags)

end State

def Part.read : Part → Value → Option Value
  | .strain, .bid b _ => some (.strain b.strain)
  | .level, .bid b _ => some (.nat b.level)
  | .gameLevel, .bid b _ => some (.nat b.strain.gameLevel)
  | .tag, .bid _ t => some (.name t)
  | .count, .strains l => some (.nat l.length)
  | .count, .names l => some (.nat l.length)
  | .last, .strains l => l.getLast?.map .strain
  | _, _ => none

def Expr.eval (s : State) : Expr → Option Value
  | .field f => s.read f
  | .part e p => (e.eval s).bind p.read
  | .lit v => some v
  | .who w => some (.seat (w.at s.seat))

def CallClass.holds : CallClass → Call → Bool
  | .any, _ => true
  | .bids levels strains, .bid b =>
    (levels.isEmpty || levels.contains b.level) && (strains.isEmpty || strains.contains b.strain)
  | .bids _ _, _ => false

def Among.holds (s : State) (v : Value) : Among → Bool
  | .cls c => match v with
    | .bid b _ => c.holds (.bid b)
    | .call k => c.holds k
    | _ => false
  | .tag t => match v with
    | .bid _ t' => t == t'
    | _ => false
  | .team t => match v with
    | .seat seat => seat.side == t.at s.seat
    | _ => false
  | .strains l => match v with
    | .strain t => l.contains t
    | _ => false
  | .expr e => match v, e.eval s with
    | .strain t, some (.strains l) => l.contains t
    | .name x, some (.names l) => l.contains x
    | _, _ => false

/-- Where a value falls in order, for `<` and the like: counts by number,
strains clubs to notrump. -/
def Value.order? : Value → Option Nat
  | .nat n => some n
  | .strain t => some t.order
  | _ => none

def Cmp.holds (op : Cmp) (a b : Value) : Bool :=
  match op with
  | .eq => a == b
  | .ne => a != b
  | _ => match a.order?, b.order? with
    | some x, some y => match op with
      | .lt => x < y | .le => x ≤ y | .gt => x > y | .ge => x ≥ y
      | _ => false
    | _, _ => false

def Guard.eval (s : State) : Guard → Bool
  | .yes => true
  | .and g h => g.eval s && h.eval s
  | .or g h => g.eval s || h.eval s
  | .not g => !g.eval s
  | .holds e => match e.eval s with
    | some (.bool false) | none => false
    | some _ => true
  | .cmp op a b => match a.eval s, b.eval s with
    | some x, some y => op.holds x y
    | _, _ => false
  | .mem e among => match e.eval s with
    | some v => among.holds s v
    | none => false

namespace Guard

/-- `a, b` in a guard. -/
def all : List Guard → Guard
  | [] => yes
  | [g] => g
  | g :: gs => .and g (all gs)

private def oneHeart : Bid := ⟨1, .suit .hearts, by decide⟩

/-- North opens 1H and East passes: South is to call. -/
private def afterOneHeartPass : State :=
  ((State.start .north).step (.bid oneHeart) { shows := 0 }).step .pass { shows := 0 }

/-- `partner-opened 1-major as M`, with `M` hearts. -/
private def partnerOpenedMajor (m : Suit) : Guard := all
  [ .cmp .eq (.field .openingSeat) (.who .partner),
    .mem (.field .openingBid) (.cls (.bids [1] [.suit .hearts, .suit .spades])),
    .cmp .eq (.part (.field .openingBid) .strain) (.lit (.strain (.suit m))) ]

/-- `uncontested`. -/
private def uncontested : Guard := .not (.holds (.field (.side .them .acted)))

example : (partnerOpenedMajor .hearts).eval afterOneHeartPass = true := by decide

example : (partnerOpenedMajor .spades).eval afterOneHeartPass = false := by decide

example : uncontested.eval afterOneHeartPass = true := by decide

/-- East, after North's 1H: the opening is not East's partner's. -/
example : (partnerOpenedMajor .hearts).eval
    ((State.start .north).step (.bid oneHeart) { shows := 0 }) = false := by decide

end Guard

end Bid
