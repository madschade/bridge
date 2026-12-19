import Bid.Hands.Team
import Bid.Spec.Language.Guard
import Bid.Spec.Language.Best
import Bid.Spec.Hands.Placement
import Bid.Spec.Language.Force
import Bid.Spec.Hands.Constraint

/-!
Rules, situations and systems as written, and the offers a system makes at a
state: the call, the rule that makes it, its tier and the hands it needs.

A system is its openings and its situations. At each position the situations
whose guards hold give the rules, in tiers: the most specific situation that is
not a fallback, and after it, if it is `partial` or there is none, the most
specific fallback. A rule of an earlier tier that fits a hand beats any rule of
a later one; within a tier, higher priority wins (`Offer.beats`). A hand takes
the best offer it fits, else the catch-all (`pickAny`); the state after a call
is what its rule does and the hands that take it (`advanceIn`).
-/

namespace Bid

/-- The call a rule makes: a fixed call, or the `n`th cheapest bid in a strain
above the standing bid (`^H` is the 0th). -/
inductive CallPattern where
  | fixed (c : Call)
  | cheapest (strain : Strain) (n : Nat)
  deriving Repr

def CallPattern.at (s : State) : CallPattern → Option Call
  | .fixed c => some c
  | .cheapest t n =>
    let above := Bid.all.filter fun b =>
      b.strain == t && s.standing.all fun (sb, _) => b.rank > sb.rank
    above[n]?.map .bid

/-- The hands a rule needs, with partnership totals left to resolve at a
state: `team-hcp-max 25+, (H 4+ | S 4+)`. -/
inductive Needs where
  | plain (c : Constraint)
  | total (t : Total) (want : Range)
  | and (a b : Needs)
  | or (a b : Needs)
  deriving Repr, Inhabited

/-- The constraint `n` is, with each total resolved against partner's bounds,
which are read only if `n` has a total. A total is `Team.resolve`: proved
exact for `team-hcp`, `team-sp` and suit totals, and for `team-aces` and
`team-kings` on every class partner can hold something opposite
(`Bid/Hands/TeamLemmas.lean`). -/
def Needs.resolve (partner : Thunk Bounds) : Needs → Constraint
  | .plain c => c
  | .total t want => Team.resolve partner.get want t
  | .and a b => (a.resolve partner).conjoin (b.resolve partner)
  | .or a b => (a.resolve partner).disjoin (b.resolve partner)

/-- What a rule says to people. It has no effect on which call is chosen. -/
structure Meaning where
  shows : List String := []
  denies : List String := []
  why : String := ""
  instruction : String := ""
  alias : String := ""
  /-- The rule's `@` tag as written, whether or not a guard reads it. -/
  convention : String := ""
  deriving Repr

structure Rule where
  guard : Guard := .yes
  call : CallPattern
  /-- The hands it needs, by the suit the side has agreed, which `sp` reads
  when the rule names no trump of its own; none where it cannot be read. -/
  needs : Option Suit → Option Needs := fun _ => some (.plain .any)
  /-- Why the needs cannot be read where they cannot: a message and a hint. -/
  needsProblem : Option Suit → Option (String × String) := fun _ => none
  /-- A bare `else`: it takes the hands within `needs` no offered rule fits. -/
  catchAll : Bool := false
  /-- An `else` with needs of its own, which must be the hands its siblings leave. -/
  isElse : Bool := false
  priority : Int := 0
  force : Force := .none
  asking : Option String := none
  agree : Option Suit := none
  sets : List String := []
  /-- The tag the state records for the call: the rule's `@` tag where some
  guard reads it, else empty. -/
  tag : Tag := ""
  meaning : Meaning := {}
  /-- Where it is written, `file:line`, and its needs as written: for
  diagnostics. -/
  loc : String := ""
  needsText : String := ""

/-- An `on` set: where it applies, how specific it is, whether it is a fallback
or partial, the hands its catch-all is confined to, and its rules. -/
structure Situation where
  /-- Where it is written, for people. -/
  source : String := ""
  /-- What kind of set it is (`on`, `root`) and its guard as written: for
  diagnostics. -/
  kind : String := "on"
  guardText : String := ""
  /-- Its name, and its `domain` and `trump` as written with its variables
  filled in: what tells two situations apart where positions are shared. -/
  name : String := ""
  domainText : String := ""
  trumpText : String := ""
  guard : Guard := .yes
  specificity : Nat := 0
  fallback : Bool := false
  isPartial : Bool := false
  /-- Every hand that can reach a position it applies at must get a call. -/
  cover : Bool := false
  domain : Constraint := .any
  rules : List Rule := []

structure System where
  /-- The openings: the rules at the start of the auction. -/
  root : Situation
  /-- Most specific first; among equals, in the order written. -/
  situations : List Situation
  /-- How many calls deep the system describes the auction. -/
  maxDepth : Nat := 24

/-- A call the system offers at a state, the rule that makes it, its tier, and
the hands the rule needs there. -/
structure Offer where
  rule : Rule
  call : Call
  tier : Nat
  needs : Constraint

/-- The offer of `call` by `rule` in tier `tier`, with what it needs there. -/
def Offer.make (rule : Rule) (call : Call) (tier : Nat) (needs : Constraint) : Offer :=
  ⟨rule, call, tier, needs⟩

/-- The calls offered at a state, the catch-all, if there is one, and the hands
the catch-all is confined to. -/
structure Offers where
  offers : List Offer := []
  catchAll : Option Offer := none
  domain : Constraint := .any

/-- Does `a` beat `b` for a hand both fit: an earlier tier, or the same tier
and a higher priority? -/
def Offer.beats (a b : Offer) : Bool :=
  a.tier < b.tier || (a.tier == b.tier && a.rule.priority > b.rule.priority)

theorem Offer.beats_irrefl (a : Offer) : a.beats a = false := by
  simp [Offer.beats]

theorem Offer.beats_trans (a b c : Offer) (hab : a.beats b = true) (hbc : b.beats c = true) :
    a.beats c = true := by
  simp only [Offer.beats, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at *
  omega

namespace System

/-- The most specific situation of one kind (fallback or not) whose guard holds
at `s`: the first written among equals. -/
def mostSpecific (sys : System) (s : State) (fallback : Bool) : Option Situation :=
  sys.situations.find? fun x => x.fallback == fallback && x.guard.eval s

/-- The situations whose rules apply at `s`, in tiers, given the most
specific situation of each kind there: the openings at the start; else the
most specific situation, and after it, if it is partial or there is none, the
most specific fallback. Nothing once the auction is over or past the system's
depth. -/
def tiersBy (sys : System) (s : State) (mostSpecific : Bool → Option Situation) : List Situation :=
  if s.finished || s.depth ≥ sys.maxDepth then []
  else if s.depth == 0 then [sys.root]
  else
    match mostSpecific false with
    | some x => if x.isPartial then x :: (mostSpecific true).toList else [x]
    | none => (mostSpecific true).toList

/-- The situations whose rules apply at `s`, in tiers (`tiersBy`). -/
def tiers (sys : System) (s : State) : List Situation := sys.tiersBy s (sys.mostSpecific s)

/-- The offer a hand of class `c`, at index `i`, with its honours at `p`, takes
from `o`: the best that fits it, the first written among equals; failing that,
the catch-all, if the hand is within its needs and in `dealable`. -/
def pickClass (o : Offers) (dealable : Bool) (c : HandClass) (p : Placement) : Option Offer :=
  (best (·.needs.holdsAt c p) Offer.beats o.offers).or
    (o.catchAll.filter fun x => x.needs.holdsAt c p && o.domain.holdsAt c p && dealable)

/-- The offer the hand of class `i`, with its honours at `p`, takes from `o`;
`dealable` says whether the deck allows the class. -/
def pick (o : Offers) (dealable : Bool) (i : Nat) (p : Placement) : Option Offer :=
  HandClass.all[i]?.bind (pickClass o dealable · p)


/-- Does some offer ask where honours are? Then which call a hand chooses can
depend on its placement, not only its class. -/
def _root_.Bid.Offers.refined (o : Offers) : Bool := o.offers.any (·.needs.hasPlaced)

/-- Does class `i`, which the seat can be dealt where `dealable`, show `call`
at a position with offers `o`? Where offers ask where honours are, when the
seat can be dealt it and some placement of it chooses it; elsewhere, when the
class chooses it, at any placement. -/
def showsAt (o : Offers) (dealable : Bool) (call : Call) (i : Nat) : Bool :=
  if o.refined then
    dealable && match HandClass.all[i]? with
      | some c => (placements c).any fun p => (pick o dealable i p).any (·.call == call)
      | none => false
  else (pick o dealable i default).any (·.call == call)

/-- The offer of `call` in `o`, if there is one. -/
def _root_.Bid.Offers.find (o : Offers) (call : Call) : Option Offer :=
  (o.offers.find? (·.call == call)).or (o.catchAll.filter (·.call == call))

/-- The suit a bid shows naturally: its own, when some term of what it needs
asks four or more cards there. -/
def showsSuitOf (call : Call) (needs : Constraint) : Option Suit :=
  match call with
  | .bid ⟨_, .suit t, _⟩ =>
    if needs.terms.any fun term => term.bounds.any fun b =>
        b.metric == .length t && b.range.min.any (· ≥ 4) then some t
    else none
  | _ => none

/-- The state after `call`, given the offers at `s` and the hands each call
shows there (`shownBy`): what the hands that choose it show, and what its rule
does. A call the system does not offer shows every hand and does nothing. -/
def advanceIn (offers : Offers) (shows : Call → Nat) (s : State) (call : Call) : State :=
  match offers.find call with
  | none => s.step call { shows := Mask.full }
  | some o =>
    let r := o.rule
    s.step call
      { shows := shows call, force := r.force, asking := r.asking,
        agree := r.agree, showsSuit := showsSuitOf call o.needs, sets := r.sets, tag := r.tag }

/-- The offer a hand of class `c`, with its honours at `p`, takes from `o`,
whether or not the seat could hold it: the best that fits it, the first
written among equals; failing that, the catch-all, if there is one. -/
def pickAny (o : Offers) (c : HandClass) (p : Placement) : Option Offer :=
  (best (·.needs.holdsAt c p) Offer.beats o.offers).or o.catchAll

/-- Where `pickClass` takes an offer, `pickAny` takes the same one. -/
theorem pickAny_of_pickClass {o : Offers} {dealable : Bool} {c : HandClass} {p : Placement} {x : Offer}
    (h : pickClass o dealable c p = some x) : pickAny o c p = some x := by
  unfold pickClass at h
  unfold pickAny
  cases hb : best (·.needs.holdsAt c p) Offer.beats o.offers with
  | some a =>
    rw [hb, Option.some_or] at h
    rw [Option.some_or]
    exact h
  | none =>
    rw [hb, Option.none_or, Option.filter_eq_some_iff] at h
    rw [Option.none_or]
    exact h.1

end System

end Bid
