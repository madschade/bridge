import Bid.Core.Guard
import Bid.Hands.Team
import Bid.Core.Best
import Bid.Core.Lists
import Bid.Hands.Honours

/-!
Rules and systems, and what a system does at a state: which calls it offers,
which call each hand chooses (`choose`), and which hands each call shows
(`shown`). `System.advance` is the state after a call, with what it shows.

A system is its openings and its situations. At each position the situations
whose guards hold give the rules, in tiers (`System.tiers`): the most specific
situation that is not a fallback, and after it, if it is `partial` or there is
none, the most specific fallback. A rule of an earlier tier that fits a hand
beats any rule of a later one; within a tier, higher priority wins. Each call
is offered by the first rule that makes it: a rule applies when its guard
holds, its call is legal, and some hand the seat can hold fits it. A catch-all
(a bare `else`) takes the hands within the first situation's domain that the
deck allows and no offered rule fits.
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
which are read only if `n` has a total. -/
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

/-- Bit `i`: does class `i` meet the needs of `x`, leaving out any bound on
where honours are? -/
def Offer.bits (x : Offer) : Array Bool := Mask.toBits x.needs.fastMask HandClass.all.size


theorem Offer.getD_bits (x : Offer) (i : Nat) :
    x.bits.getD i false = (HandClass.all[i]?.map x.needs.holds).getD false := by
  rw [Offer.bits, Mask.getD_toBits, Constraint.fastMask_eq, Constraint.testBit_mask]
  cases h : HandClass.all[i]? with
  | none => simp
  | some c => simp [(Array.getElem?_eq_some_iff.mp h).1]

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

namespace State

/-- The hands the seat to call can be dealt: what its calls have shown, within
what the deck leaves it, which is at most the HCP, aces and kings the other
three seats' shown hands do not already hold (and never below none). -/
def dealable (s : State) : Nat :=
  let others := [s.seat.lho, s.seat.partner, s.seat.rho]
  let floor (m : Metric) : Nat :=
    (others.map fun o => ((Mask.spread (s.facts o).shown m).map (·.1)).getD 0).sum
  let ceiling : Constraint := .ofTerm { bounds :=
    [ ⟨.hcp, { max := some (((Strength.deckHcp - floor .hcp : Nat)) : Int) }⟩,
      ⟨.aces, { max := some (((perRank - floor .aces : Nat)) : Int) }⟩,
      ⟨.kings, { max := some (((perRank - floor .kings : Nat)) : Int) }⟩ ] }
  (s.facts s.seat).shown &&& ceiling.fastMask

/-- The hands the seat to call can hold: what it can be dealt. -/
def holdable (s : State) : Nat := s.dealable

/-- The hands partner of the seat to call can hold: what partner has shown,
within the HCP the other three seats' shown hands leave; all partner has shown
if that leaves none. -/
def partnerMask (s : State) : Nat :=
  let partner := s.seat.partner
  let others := [s.seat, s.seat.lho, s.seat.rho]
  let floor := (others.map fun o => ((Mask.spread (s.facts o).shown .hcp).map (·.1)).getD 0).sum
  let ceiling : Constraint := .ofTerm { bounds :=
    [⟨.hcp, { max := some ((Strength.deckHcp : Int) - floor) }⟩] }
  let shown := (s.facts partner).shown
  let capped := shown &&& ceiling.fastMask
  if capped == 0 then shown else capped

/-- What partner of the seat to call is known to hold: the bounds of
`partnerMask`. -/
def partnerBounds (s : State) : Bounds := (Mask.bounds s.partnerMask).getD default

end State

namespace System

/-- The call `r` makes at `s`, and the hands it needs there, if it applies. -/
def makes (s : State) (partner : Thunk Bounds) (holdable : Nat) (r : Rule) : Option (Call × Constraint) :=
  match r.call.at s, r.needs (s.sideFacts s.seat.side).fit with
  | some c, some n =>
    let needs := n.resolve partner
    if r.guard.eval s && s.legal c && (r.catchAll || needs.fastMask &&& holdable != 0) then
      some (c, needs)
    else none
  | _, _ => none

/-- What working out a tier's offers noticed: a rule whose call an earlier
rule of the tier already offers, which is discarded; a rule no hand meets; or
a rule whose needs cannot be read with the suit the side has agreed. -/
inductive Notice where
  | duplicate (rule : Rule) (call : Call) (survivor : Rule)
  | unmeetable (rule : Rule) (call : Call) (needs : Constraint)
  | unreadable (rule : Rule) (call : Call) (problem : String × String)

/-- One tier's offers, given the calls earlier tiers took, and what working
them out noticed. A call this tier's earlier rules make is not offered again;
the first catch-all is kept. -/
def offerTierNoting (s : State) (partner : Thunk Bounds) (holdable : Nat) (tier : Nat) (taken : List Call)
    (rules : List Rule) : Offers × Array Notice :=
  rules.foldl (init := ({}, #[])) fun (acc, seen) r =>
    let fit := (s.sideFacts s.seat.side).fit
    match r.call.at s with
    | some c =>
      if !(r.guard.eval s && s.legal c) || taken.contains c then (acc, seen)
      else match acc.offers.find? (·.call == c) with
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
            -- A partnership total partner's calls already settle: the rule
            -- does not apply here.
            (acc, if (r.needsText.splitOn "team").length > 1 then seen else seen.push (.unmeetable r c needs))
          else if m &&& holdable == 0 then (acc, seen)
          else ({ acc with offers := acc.offers ++ [Offer.make r c tier needs] }, seen)
    | none => (acc, seen)

/-- One tier's offers (`offerTierNoting`). -/
def offerTier (s : State) (partner : Thunk Bounds) (holdable : Nat) (tier : Nat) (taken : List Call)
    (rules : List Rule) : Offers :=
  (offerTierNoting s partner holdable tier taken rules).1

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

/-- The offers of tiers `ts` at `s`, given the hands the seat can hold and
partner's bounds, worked out only if a rule reads a partnership total, and
what working them out noticed. Each tier sees the calls the tiers before it
took, the first catch-all's included; only the first catch-all is kept. -/
def offersNoting (s : State) (ts : List Situation) (holdable : Nat) (partner : Thunk Bounds) :
    Offers × Array Notice :=
  let (out, _, _, seen) := ts.foldl (init := (({} : Offers), ([] : List Call), 0, (#[] : Array Notice)))
    fun (acc, taken, tier, seen) x =>
      let (o, more) := offerTierNoting s partner holdable tier taken x.rules
      let catchAll := acc.catchAll.or o.catchAll
      let taken := taken ++ o.offers.map (·.call) ++ (catchAll.map (·.call)).toList
      ({ offers := acc.offers ++ o.offers, catchAll, domain := acc.domain }, taken, tier + 1, seen ++ more)
  ({ out with domain := (ts.head?.map (·.domain)).getD .any }, seen)

/-- The offers of tiers `ts` at `s` (`offersNoting`). -/
def offersOf (s : State) (ts : List Situation) (holdable : Nat) (partner : Thunk Bounds) : Offers :=
  (offersNoting s ts holdable partner).1

/-- Every tier's offers at `s`, given the hands the seat can hold. -/
def offersWith (sys : System) (s : State) (holdable : Nat) : Offers :=
  offersOf s (sys.tiers s) holdable (Thunk.mk fun _ => s.partnerBounds)

/-- Every tier's offers at `s`. -/
def offersAt (sys : System) (s : State) : Offers := sys.offersWith s s.holdable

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

/-- The offer a hand of class `i`, with its honours at `p`, chooses at `s`. -/
def choose (sys : System) (s : State) (i : Nat) (p : Placement) : Option Offer :=
  pick (sys.offersAt s) (s.dealable.testBit i) i p

/-- Does some offer ask where honours are? Then which call a hand chooses can
depend on its placement, not only its class. -/
def _root_.Bid.Offers.refined (o : Offers) : Bool := o.offers.any (·.needs.hasPlaced)

/-- Does class `i` show `call` at a position with offers `o`? Where offers ask
where honours are, when some placement of a class the seat can hold chooses it;
elsewhere, when the class chooses it, at any placement. -/
def showsAt (o : Offers) (dealable holdable : Bool) (call : Call) (i : Nat) : Bool :=
  if o.refined then
    holdable && match HandClass.all[i]? with
      | some c => (placements c).any fun p => (pick o dealable i p).any (·.call == call)
      | none => false
  else (pick o dealable i default).any (·.call == call)

/-- The hands that show `call` given the offers `o` and the masks of the hands
the deck allows and the seat can hold. Each mask is read into an array once. -/
def shownIn (o : Offers) (dealable holdable : Nat) (call : Call) : Nat :=
  let n := HandClass.all.size
  let d := Mask.toBits dealable n
  let h := Mask.toBits holdable n
  Mask.ofArray ((Array.range n).map fun i => showsAt o (d.getD i false) (h.getD i false) call i)

theorem testBit_shownIn (o : Offers) (dealable holdable : Nat) (call : Call) (i : Nat) :
    (shownIn o dealable holdable call).testBit i =
      (decide (i < HandClass.all.size) &&
        showsAt o (dealable.testBit i) (holdable.testBit i) call i) := by
  rw [shownIn, Mask.testBit_ofArray_range]
  by_cases hi : i < HandClass.all.size
  · rw [Mask.getD_toBits, Mask.getD_toBits]
    simp only [hi, decide_true, Bool.true_and]
  · simp only [hi, decide_false, Bool.false_and]

/-- The offer a hand of class `c` with honours `r` takes from `o`, as
`pickClass` at any placement with those honours (`pickWith_of`). -/
def pickWith (o : Offers) (dealable : Bool) (c : HandClass) (r : Honours) : Option Offer :=
  (best (·.needs.holdsWith c r) Offer.beats o.offers).or
    (o.catchAll.filter fun x => x.needs.holdsWith c r && o.domain.holdsWith c r && dealable)

theorem pickWith_of (o : Offers) (dealable : Bool) (c : HandClass) (p : Placement) :
    pickWith o dealable c (Honours.of p) = pickClass o dealable c p := by
  simp only [pickWith, pickClass, Constraint.holdsWith_of]

/-- The classes that meet the bounds of `t`, as bits. -/
def _root_.Bid.Term.bits (t : Term) : Array Bool := Mask.toBits t.fastMask HandClass.all.size

theorem _root_.Bid.Term.getD_bits (t : Term) {i : Nat} {c : HandClass} (hc : HandClass.all[i]? = some c) :
    t.bits.getD i false = t.holds c := by
  have hi : i < HandClass.all.size := (Array.getElem?_eq_some_iff.mp hc).1
  rw [Term.bits, Mask.getD_toBits, Term.testBit_fastMask, hc, decide_eq_true hi, Option.map_some,
    Option.getD_some, Bool.true_and]

/-- Each term of `k` that some class in `held` meets the bounds of, with the
classes that meet them, as bits. A term no class in `held` meets is left out:
for a class in `held` its bit is false anyway (`holdsBits_termBitsIn`). -/
def termBitsIn (held : Nat) (k : Constraint) : List (Term × Array Bool) :=
  (k.terms.filter fun t => t.fastMask &&& held != 0).map fun t => (t, t.bits)

/-- Does the hand of class `i` with honours `r` meet some term of `tb`: its
bit, and the term's bounds on where honours are? -/
def holdsBits (tb : List (Term × Array Bool)) (i : Nat) (r : Honours) : Bool :=
  tb.any fun e => e.2.getD i false && e.1.placed.all fun (m, rg) => rg.contains (m.read r)

theorem holdsBits_termBitsIn (held : Nat) (k : Constraint) {i : Nat} {c : HandClass}
    (hc : HandClass.all[i]? = some c) (hh : held.testBit i = true) (r : Honours) :
    holdsBits (termBitsIn held k) i r = k.holdsWith c r := by
  unfold holdsBits termBitsIn Constraint.holdsWith
  induction k.terms with
  | nil => rfl
  | cons t ts ih =>
    rw [List.filter_cons]
    by_cases hz : (t.fastMask &&& held != 0) = true
    · rw [ite_eq_left hz, List.map_cons, List.any_cons, List.any_cons, ih, Term.getD_bits t hc, Term.holdsWith]
    · rw [ite_eq_right hz, List.any_cons, ← ih]
      have h0 : t.fastMask &&& held = 0 := by
        rw [Bool.not_eq_true, bne_eq_false_iff_eq] at hz; exact hz
      have ht : t.holds c = false := by
        have h := congrArg (·.testBit i) h0
        simp only [Nat.testBit_and, hh, Bool.and_true, Nat.zero_testBit, Term.testBit_fastMask, hc,
          Option.map_some, Option.getD_some] at h
        exact h
      rw [Term.holdsWith, ht, Bool.false_and, Bool.false_or]

/-- What `pickBits` reads at a position: each offer, the catch-all and the
domain with their terms' bits, worked out once for every class and its honours. -/
structure HonourTables where
  offers : List (Offer × List (Term × Array Bool))
  catchAll : Option (Offer × List (Term × Array Bool))
  domain : List (Term × Array Bool)

def HonourTables.of (held : Nat) (o : Offers) : HonourTables :=
  ⟨o.offers.map fun x => (x, termBitsIn held x.needs), o.catchAll.map fun x => (x, termBitsIn held x.needs),
    termBitsIn held o.domain⟩

/-- `pickWith` for the class at index `i`, by the tables. -/
def pickBits (tbl : HonourTables) (dealable : Bool) (i : Nat) (r : Honours) : Option Offer :=
  ((best (fun x => holdsBits x.2 i r) (fun a b => a.1.beats b.1) tbl.offers).map (·.1)).or
    ((tbl.catchAll.filter fun x => holdsBits x.2 i r && holdsBits tbl.domain i r && dealable).map (·.1))

theorem pickBits_eq (o : Offers) (dealable : Bool) (held : Nat) {i : Nat} {c : HandClass}
    (hc : HandClass.all[i]? = some c) (hh : held.testBit i = true) (r : Honours) :
    pickBits (HonourTables.of held o) dealable i r = pickWith o dealable c r := by
  have hb : best (·.needs.holdsWith c r) Offer.beats o.offers =
      (best (fun x => holdsBits x.2 i r) (fun a b => a.1.beats b.1)
        (o.offers.map fun x => (x, termBitsIn held x.needs))).map (·.1) := by
    conv => lhs; rw [show o.offers = (o.offers.map fun x => (x, termBitsIn held x.needs)).map (·.1) by
      simp [List.map_map, Function.comp_def]]
    rw [best_map]
    congr 1
    apply best_congr
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    simp [holdsBits_termBitsIn _ _ hc hh]
  unfold pickBits pickWith HonourTables.of
  rw [hb]
  congr 1
  cases o.catchAll with
  | none => rfl
  | some x =>
    simp only [Option.map_some, Option.filter_some, holdsBits_termBitsIn _ _ hc hh]
    split <;> rfl

/-- The tables with only the offers class `i` can meet: those with a term
whose bounds it meets. -/
def HonourTables.forClass (tbl : HonourTables) (i : Nat) : HonourTables :=
  { tbl with offers := tbl.offers.filter fun x => x.2.any (·.2.getD i false) }

theorem pickBits_forClass (tbl : HonourTables) (dealable : Bool) (i : Nat) (r : Honours) :
    pickBits (tbl.forClass i) dealable i r = pickBits tbl dealable i r := by
  unfold pickBits HonourTables.forClass
  simp only
  rw [best_filter]
  intro x hx
  obtain ⟨e, he, h⟩ := List.any_eq_true.mp hx
  exact List.any_eq_true.mpr ⟨e, he, (Bool.and_eq_true _ _ ▸ h).1⟩

/-- `pickClass` for class `i`, `c`, where no offer's needs bound where honours
are: each offer's test is its bit for `i` in `bits`. -/
def pickPlain (o : Offers) (bits : List (Offer × Array Bool)) (dealable : Bool) (i : Nat) (c : HandClass) :
    Option Offer :=
  ((best (fun x => x.2.getD i false) (fun a b => a.1.beats b.1) bits).map (·.1)).or
    (o.catchAll.filter fun x => x.needs.holdsAt c default && o.domain.holdsAt c default && dealable)


theorem pickPlain_eq (o : Offers) (dealable : Bool) {i : Nat} {c : HandClass}
    (hc : HandClass.all[i]? = some c) (plain : o.refined = false) :
    pickPlain o (o.offers.map fun x => (x, x.bits)) dealable i c = pickClass o dealable c default := by
  have hb : best (·.needs.holdsAt c default) Offer.beats o.offers =
      (best (fun x => x.2.getD i false) (fun a b => a.1.beats b.1)
        (o.offers.map fun x => (x, x.bits))).map (·.1) := by
    conv => lhs; rw [show o.offers = (o.offers.map fun x => (x, x.bits)).map (·.1) by
      simp [List.map_map, Function.comp_def]]
    rw [best_map]
    congr 1
    apply best_congr
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    simp only [Function.comp_def, Offer.getD_bits, hc, Option.map_some, Option.getD_some]
    have : y.needs.hasPlaced = false := by
      have := List.any_eq_false.mp plain y hy
      simpa using this
    exact Constraint.holdsAt_of_hasPlaced this c default
  unfold pickPlain pickClass
  rw [hb]

/-- The calls class `i` shows at a position with offers `o`: the one it
chooses, or where offers ask where honours are, those its honours choose,
read off the tables `tbl` of `o`, less the offers the class cannot meet; else
the one it chooses, read off each offer's bits `bits`. Each table is built the
first time a class reads it. -/
def callsAt (o : Offers) (bits : Thunk (List (Offer × Array Bool))) (tbl : Thunk HonourTables)
    (dealable holdable : Bool) (i : Nat) : List Call :=
  if o.refined then
    if holdable then
      let forClass := tbl.get.forClass i
      (honoursOf i).filterMap fun r => (pickBits forClass dealable i r).map (·.call)
    else []
  else match HandClass.all[i]? with
    | some c => ((pickPlain o bits.get dealable i c).map (·.call)).toList
    | none => []

/-- Each offer's bits, for `callsAt` where no offer's needs bound where honours
are. -/
def plainBits (o : Offers) : List (Offer × Array Bool) := o.offers.map fun x => (x, x.bits)

theorem contains_callsAt (o : Offers) (dealable holdable : Bool) (held : Nat) (call : Call) (i : Nat)
    (hh : holdable = true → held.testBit i = true) :
    (callsAt o (Thunk.mk fun _ => plainBits o) (Thunk.mk fun _ => HonourTables.of held o) dealable holdable i).contains call =
      showsAt o dealable holdable call i := by
  unfold callsAt showsAt
  rw [thunk_get, thunk_get]
  split
  · cases holdable
    · simp
    · simp only [Bool.true_and, ↓reduceIte]
      cases hc : HandClass.all[i]? with
      | none => simp [honoursOf, honoursTable, hc]
      | some c =>
        rw [honoursOf_eq hc]
        rw [Bool.eq_iff_iff]
        simp only [List.contains_iff_mem, List.mem_filterMap, List.any_eq_true, Option.map_eq_some_iff,
          Option.any_eq_true, beq_iff_eq, pick, hc, Option.bind_some, pickBits_forClass,
          pickBits_eq o dealable held hc (hh rfl)]
        constructor
        · rintro ⟨r, hr, x, hx, rfl⟩
          obtain ⟨p, hp, rfl⟩ := mem_honours.mp hr
          exact ⟨p, hp, x, by rw [← pickWith_of]; exact hx, rfl⟩
        · rintro ⟨p, hp, x, hx, rfl⟩
          exact ⟨Honours.of p, mem_honours.mpr ⟨p, hp, rfl⟩, x, by rw [pickWith_of]; exact hx, rfl⟩
  · rename_i plain
    unfold pick
    cases hc : HandClass.all[i]? with
    | none => simp
    | some c =>
      simp only [Option.bind_some]
      rw [plainBits, pickPlain_eq o dealable hc (by simpa using plain)]
      cases pickClass o dealable c default
      · simp
      · simp only [Option.map_some, Option.toList_some, List.contains_cons, List.contains_nil,
          Bool.or_false, Option.any_some]
        exact BEq.comm

/-- The calls each class shows given the offers `o` and the masks of the hands
the deck allows and the seat can hold: one pass, from which `shownOf` reads
each call's hands. -/
def callsIn (o : Offers) (dealable holdable : Nat) : Array (List Call) :=
  let n := HandClass.all.size
  let d := Mask.toBits dealable n
  let h := Mask.toBits holdable n
  let bits := Thunk.mk fun _ => plainBits o
  let tbl := Thunk.mk fun _ => HonourTables.of holdable o
  (Array.range n).map fun i => callsAt o bits tbl (d.getD i false) (h.getD i false) i

/-- The classes whose calls include `call`. -/
def shownOf (calls : Array (List Call)) (call : Call) : Nat :=
  Mask.ofArray (calls.map (·.contains call))


theorem shownOf_callsIn (o : Offers) (dealable holdable : Nat) (call : Call) :
    shownOf (callsIn o dealable holdable) call = shownIn o dealable holdable call := by
  unfold shownOf callsIn shownIn
  rw [Array.map_map]
  congr 2
  funext i
  simp only [Function.comp_def]
  exact contains_callsAt o _ _ holdable call i fun h => by
    rw [Mask.getD_toBits, Bool.and_eq_true] at h; exact h.2

/-- Do classes `i` and `j` read alike off `ts`: the same bit in each term's bits? -/
def sameBits (ts : List (Term × Array Bool)) (i j : Nat) : Bool :=
  ts.all fun e => e.2.getD i false == e.2.getD j false

/-- Do classes `i` and `j` read alike off the tables? Then `pickBits` picks
alike for them (`pickBits_agree`). -/
def HonourTables.agree (tbl : HonourTables) (i j : Nat) : Bool :=
  tbl.offers.all (sameBits ·.2 i j) && tbl.catchAll.all (sameBits ·.2 i j) && sameBits tbl.domain i j

theorem HonourTables.agree_self (tbl : HonourTables) (i : Nat) : tbl.agree i i = true := by
  unfold HonourTables.agree sameBits
  cases tbl.catchAll <;> simp

theorem holdsBits_same {ts : List (Term × Array Bool)} {i j : Nat} (h : sameBits ts i j = true) (r : Honours) :
    holdsBits ts i r = holdsBits ts j r := by
  unfold holdsBits
  unfold sameBits at h
  induction ts with
  | nil => rfl
  | cons e es ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [List.any_cons, List.any_cons, ih h.2, beq_iff_eq.mp h.1]

theorem pickBits_agree {tbl : HonourTables} {i j : Nat} (h : tbl.agree i j = true) (dealable : Bool) (r : Honours) :
    pickBits tbl dealable i r = pickBits tbl dealable j r := by
  unfold HonourTables.agree at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hoffers, hcatch⟩, hdomain⟩ := h
  unfold pickBits
  rw [best_congr _ _ (g := fun x => holdsBits x.2 j r)
    (fun x hx => holdsBits_same (List.all_eq_true.mp hoffers x hx) r), holdsBits_same hdomain r]
  congr 1
  cases hc : tbl.catchAll with
  | none => rfl
  | some x =>
    rw [hc] at hcatch
    simp only [Option.all_some] at hcatch
    simp only [Option.filter_some, holdsBits_same hcatch r]

/-- The call class `j` makes with honours `r`, by the tables. -/
def pickCall (tbl : HonourTables) (dealable : Array Bool) (j : Nat) (r : Honours) : Option Call :=
  (pickBits (tbl.forClass j) (dealable.getD j false) j r).map Offer.call

/-- For `callsShared`: at `slot * keyCount + k`, a class and the call it makes
with honours `Honours.ofKey k`, once worked out. -/
abbrev Filed := Array (Option (Nat × Option Call))

/-- Each entry of `t` is the call its class makes with its key's honours. -/
def Filed.Sound (tbl : HonourTables) (dealable : Array Bool) (t : Filed) : Prop :=
  ∀ key j v, t[key]? = some (some (j, v)) → v = pickCall tbl dealable j (Honours.ofKey (key % keyCount))

theorem Filed.sound_append (tbl : HonourTables) (dealable : Array Bool) (t : Filed) (n : Nat)
    (h : Filed.Sound tbl dealable t) : Filed.Sound tbl dealable (t ++ Array.replicate n none) := by
  intro key j v hk
  rw [Array.getElem?_append] at hk
  split at hk
  · exact h key j v hk
  · simp [Array.getElem?_replicate] at hk

/-- The call class `j` makes with honours `Honours.ofKey k`, read from `t` at
`key` where filed there for `j`, else worked out and filed. -/
def callFiled (tbl : HonourTables) (dealable : Array Bool) (j key k : Nat) (t : Filed) : Option Call × Filed :=
  match t[key]? with
  | some (some (j', v)) =>
    if j' == j then (v, t)
    else let v := pickCall tbl dealable j (Honours.ofKey k); (v, t.setIfInBounds key (some (j, v)))
  | _ => let v := pickCall tbl dealable j (Honours.ofKey k); (v, t.setIfInBounds key (some (j, v)))

theorem callFiled_spec (tbl : HonourTables) (dealable : Array Bool) (j key k : Nat) (t : Filed)
    (hk : key % keyCount = k) (h : Filed.Sound tbl dealable t) :
    (callFiled tbl dealable j key k t).1 = pickCall tbl dealable j (Honours.ofKey k) ∧
      Filed.Sound tbl dealable (callFiled tbl dealable j key k t).2 := by
  have fresh : Filed.Sound tbl dealable (t.setIfInBounds key (some (j, pickCall tbl dealable j (Honours.ofKey k)))) := by
    intro key' j' v' h'
    rw [Array.getElem?_setIfInBounds] at h'
    split at h'
    · rename_i he
      subst he
      split at h'
      · cases h'; rw [hk]
      · cases h'
    · exact h key' j' v' h'
  unfold callFiled
  split
  · rename_i j' v hv
    split
    · rename_i hj
      rw [beq_iff_eq] at hj
      subst hj
      exact ⟨by rw [h key j' v hv, hk], h⟩
    · exact ⟨rfl, fresh⟩
  · exact ⟨rfl, fresh⟩

/-- The calls class `j`, in slot `slot`, makes with the honours of each key of
`ks`. -/
def callsKeyed (tbl : HonourTables) (dealable : Array Bool) (slot j : Nat) : List Nat → Filed → List Call × Filed
  | [], t => ([], t)
  | k :: ks, t =>
    let here := callFiled tbl dealable j (slot * keyCount + k) k t
    let rest := callsKeyed tbl dealable slot j ks here.2
    (here.1.toList ++ rest.1, rest.2)

theorem callsKeyed_spec (tbl : HonourTables) (dealable : Array Bool) (slot j : Nat) (ks : List Nat)
    (hks : ∀ k ∈ ks, k < keyCount) :
    ∀ t, Filed.Sound tbl dealable t →
      (callsKeyed tbl dealable slot j ks t).1 = ks.filterMap (fun k => pickCall tbl dealable j (Honours.ofKey k)) ∧
        Filed.Sound tbl dealable (callsKeyed tbl dealable slot j ks t).2 := by
  induction ks with
  | nil => intro t h; exact ⟨rfl, h⟩
  | cons k ks ih =>
    intro t h
    have hkey : (slot * keyCount + k) % keyCount = k := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt (hks k (List.mem_cons_self ..))
    obtain ⟨e1, e2⟩ := callFiled_spec tbl dealable j _ k t hkey h
    obtain ⟨r1, r2⟩ := ih (fun k hk => hks k (List.mem_cons_of_mem _ hk)) _ e2
    refine ⟨?_, r2⟩
    unfold callsKeyed
    dsimp only
    rw [r1, e1, List.filterMap_cons]
    cases pickCall tbl dealable j (Honours.ofKey k) <;> rfl

/-- `callsAt` for each class of `is`, onto `out`, where the offers ask where
honours are. A class that reads alike off the tables, with the same bit in
`dealable`, as one of `reps` (each with its slot) takes that one's call for
each honours, filed in `t`; else it is a new one. -/
def callsShared (tbl : HonourTables) (dealable holdable : Array Bool) :
    List Nat → List (Nat × Nat) → Filed → Array (List Call) → Array (List Call)
  | [], _, _, out => out
  | i :: is, reps, t, out =>
    if holdable.getD i false then
      let kh := keyedOf i
      let rest := kh.rest.filterMap (pickCall tbl dealable i)
      let d := dealable.getD i false
      match reps.find? (fun (_, j) => dealable.getD j false == d && tbl.agree i j) with
      | some (slot, j) =>
        let keyed := callsKeyed tbl dealable slot j kh.keys t
        callsShared tbl dealable holdable is reps keyed.2 (out.push (keyed.1 ++ rest))
      | none =>
        let slot := reps.length
        let keyed := callsKeyed tbl dealable slot i kh.keys (t ++ Array.replicate keyCount none)
        callsShared tbl dealable holdable is ((slot, i) :: reps) keyed.2 (out.push (keyed.1 ++ rest))
    else callsShared tbl dealable holdable is reps t (out.push [])

/-- What class `i` makes of `callsAt` where the offers ask where honours are,
by its honours' keys. -/
theorem contains_keyed (tbl : HonourTables) (dealable : Array Bool) (i j : Nat) (call : Call)
    (hd : dealable.getD j false = dealable.getD i false) (ha : tbl.agree i j = true) :
    ((((keyedOf i).keys.filterMap fun k => pickCall tbl dealable j (Honours.ofKey k)) ++
        (keyedOf i).rest.filterMap (pickCall tbl dealable i)).contains call) =
      ((honoursOf i).filterMap fun r => (pickBits tbl (dealable.getD i false) i r).map Offer.call).contains call := by
  have hj : ∀ r, pickCall tbl dealable j r = (pickBits tbl (dealable.getD i false) i r).map Offer.call := by
    intro r; rw [pickCall, pickBits_forClass, hd, pickBits_agree ha]
  have hi : ∀ r, pickCall tbl dealable i r = (pickBits tbl (dealable.getD i false) i r).map Offer.call := by
    intro r; rw [pickCall, pickBits_forClass]
  rw [Bool.eq_iff_iff]
  simp only [List.contains_iff_mem, List.mem_append, List.mem_filterMap, hj, hi, keyedOf_eq]
  exact (KeyedHonours.exists_iff (honoursOf i)
    (fun r => (pickBits tbl (dealable.getD i false) i r).map Offer.call = some call)).symm

theorem callsShared_spec (o : Offers) (refined : o.refined = true) (tbl : HonourTables)
    (dealable holdable : Array Bool) (bits : Thunk (List (Offer × Array Bool))) (call : Call) (is : List Nat) :
    ∀ reps t out, Filed.Sound tbl dealable t →
      (callsShared tbl dealable holdable is reps t out).map (·.contains call) =
        out.map (·.contains call) ++ (is.map fun i => (callsAt o bits (Thunk.mk fun _ => tbl)
          (dealable.getD i false) (holdable.getD i false) i).contains call).toArray := by
  induction is with
  | nil => intro reps t out _; simp [callsShared]
  | cons i is ih =>
    intro reps t out h
    have hat : callsAt o bits (Thunk.mk fun _ => tbl) (dealable.getD i false) (holdable.getD i false) i =
        if holdable.getD i false then
          (honoursOf i).filterMap fun r => (pickBits tbl (dealable.getD i false) i r).map Offer.call
        else [] := by
      unfold callsAt
      rw [ite_eq_left refined, thunk_get]
      split <;> simp only [pickBits_forClass]
    have step : ∀ (x : List Call) (l : List Bool),
        (out.push x).map (·.contains call) ++ l.toArray = out.map (·.contains call) ++ (x.contains call :: l).toArray := by
      intro x l; rw [← Array.toList_inj]; simp
    have keys := fun k (hk : k ∈ (keyedOf i).keys) => KeyedHonours.lt_of_mem (keyedOf_eq i ▸ hk)
    unfold callsShared
    rw [List.map_cons, hat]
    by_cases hh : holdable.getD i false = true
    · rw [ite_eq_left hh, ite_eq_left hh]
      dsimp only
      split
      · rename_i slot j hj
        have hp := List.find?_some hj
        rw [Bool.and_eq_true, beq_iff_eq] at hp
        obtain ⟨k1, k2⟩ := callsKeyed_spec tbl dealable slot j _ keys t h
        rw [ih _ _ _ k2, step, k1, contains_keyed tbl dealable i j call hp.1 hp.2]
      · obtain ⟨k1, k2⟩ := callsKeyed_spec tbl dealable reps.length i _ keys _
          (Filed.sound_append tbl dealable t keyCount h)
        rw [ih _ _ _ k2, step, k1, contains_keyed tbl dealable i i call rfl (HonourTables.agree_self tbl i)]
    · rw [ite_eq_right hh, ite_eq_right hh, ih _ _ _ h, step]

theorem range_map_onto {α β : Type} (n : Nat) (f : Nat → α) (g : α → β) :
    (Array.emptyWithCapacity n : Array α).map g ++ ((List.range n).map fun i => g (f i)).toArray =
      ((Array.range n).map f).map g := by
  rw [← Array.toList_inj]
  simp [Array.toList_range]

/-- `callsIn`, where the offers ask where honours are, each class's honours
read off those of a class that reads alike off the tables (`callsInShared_contains`). -/
def callsInShared (o : Offers) (dealable holdable : Nat) : Array (List Call) :=
  if o.refined then
    let n := HandClass.all.size
    callsShared (HonourTables.of holdable o) (Mask.toBits dealable n) (Mask.toBits holdable n)
      (List.range n) [] #[] (Array.emptyWithCapacity n)
  else callsIn o dealable holdable

theorem callsInShared_contains (o : Offers) (dealable holdable : Nat) (call : Call) :
    (callsInShared o dealable holdable).map (·.contains call) = (callsIn o dealable holdable).map (·.contains call) := by
  unfold callsInShared
  split
  · rename_i refined
    rw [callsShared_spec o refined _ _ _ (Thunk.mk fun _ => plainBits o) call _ _ _ _
      (fun _ _ _ h => by simp at h)]
    unfold callsIn
    exact range_map_onto _ _ _
  · rfl

/-- Do the offers, the catch-all and the domain leave where honours are alone?
Then each call's hands are read off masks (`shownPlain`). -/
def _root_.Bid.Offers.plain (o : Offers) : Bool :=
  !o.refined && !o.domain.hasPlaced && o.catchAll.all (!·.needs.hasPlaced)

/-- The hands that show `call` where the offers are plain: `best` over the
offers' masks, and for the catch-all the dealable hands within its needs and
the domain that no offer fits. -/
def shownPlain (o : Offers) (dealable : Nat) (call : Call) : Nat :=
  let won := bestMasks (fun x => x.needs.fastMask) Offer.beats o.offers
  let picked := orWhere (·.call == call) won
  match o.catchAll with
  | some x =>
    if x.call == call then
      let rest := x.needs.fastMask &&& o.domain.fastMask &&& dealable
      picked ||| (rest ^^^ (rest &&& orWhere (fun _ => true) won))
    else picked
  | none => picked

theorem best_none_fits {α} (beats : α → α → Bool) (l : List α) (fits : α → Bool)
    (h : ∀ x ∈ l, fits x = false) : best fits beats l = none := by
  rw [best_congr beats l (g := fun _ => false) h]
  unfold best
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, Bool.false_eq_true, ite_false]
    exact ih fun y hy => h y (by simp [hy])

theorem shownPlain_eq (o : Offers) (dealable holdable : Nat) (call : Call) (plain : o.plain = true) :
    shownPlain o dealable call = shownIn o dealable holdable call := by
  simp only [Offers.plain, Bool.and_eq_true, Bool.not_eq_true'] at plain
  obtain ⟨⟨notRefined, domPlain⟩, catchPlain⟩ := plain
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_shownIn]
  unfold showsAt
  split
  · rename_i h
    rw [notRefined] at h
    exact absurd h Bool.false_ne_true
  unfold pick
  -- Each offer's bit for `i` is whether it holds for class `i`.
  have bit : ∀ x : Offer, x.needs.fastMask.testBit i = (HandClass.all[i]?.map x.needs.holds).getD false :=
    fun x => by rw [Constraint.fastMask_eq, Constraint.testBit_mask]
  have hPicked : ∀ P : Offer → Bool,
      (orWhere P (bestMasks (fun x => x.needs.fastMask) Offer.beats o.offers)).testBit i =
        (best (fun y => (HandClass.all[i]?.map y.needs.holds).getD false) Offer.beats o.offers).any P :=
    fun P => by rw [testBit_bestMasks]; congr 1; exact best_congr _ _ fun x _ => bit x
  unfold shownPlain
  cases hc : HandClass.all[i]? with
  | none =>
    have hb : best (fun y => (HandClass.all[i]?.map y.needs.holds).getD false) Offer.beats o.offers = none :=
      best_none_fits _ _ _ fun x _ => by simp [hc]
    have hi : ¬ i < HandClass.all.size := Nat.not_lt.mpr (Array.getElem?_eq_none_iff.mp hc)
    simp only [hi, decide_false, Bool.false_and]
    cases hca : o.catchAll with
    | none => simp only; rw [hPicked, hb]; rfl
    | some x =>
      simp only
      split
      · have hb0 : best (fun _ : Offer => false) Offer.beats o.offers = none :=
          best_none_fits _ _ _ fun _ _ => rfl
        simp only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, hPicked, bit x, hc, hb0,
          Option.any_none, Option.map_none, Option.getD_none, Bool.false_and, Bool.or_false, Bool.false_xor]
      · rw [hPicked, hb]; rfl
  | some c =>
    have hi : i < HandClass.all.size := (Array.getElem?_eq_some_iff.mp hc).1
    simp only [hi, decide_true, Bool.true_and, Option.bind_some]
    have hoff : ∀ x ∈ o.offers, (HandClass.all[i]?.map x.needs.holds).getD false = x.needs.holdsAt c default :=
      fun x hx => by
        rw [hc, Option.map_some, Option.getD_some]
        have : x.needs.hasPlaced = false := by
          have := List.any_eq_false.mp notRefined x hx
          simpa using this
        exact (Constraint.holdsAt_of_hasPlaced this c default).symm
    have hB := best_congr Offer.beats o.offers hoff
    unfold pickClass
    rw [Constraint.holdsAt_of_hasPlaced domPlain c default]
    cases hca : o.catchAll with
    | none =>
      simp only [Option.filter_none, Option.or_none]
      rw [hPicked, hB]
    | some x =>
      have xPlain : x.needs.hasPlaced = false := by simpa [hca] using catchPlain
      have hAny := hPicked (fun _ => true)
      rw [hB] at hAny
      have hx1 : x.needs.fastMask.testBit i = x.needs.holds c := by
        rw [bit x, hc, Option.map_some, Option.getD_some]
      have hd1 : o.domain.fastMask.testBit i = o.domain.holds c := by
        rw [Constraint.fastMask_eq, Constraint.testBit_mask, hc, Option.map_some, Option.getD_some]
      simp only [Option.filter_some, Constraint.holdsAt_of_hasPlaced xPlain c default]
      by_cases hx : (x.call == call) = true
      · simp only [hx, ite_true, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, hAny, hPicked, hB, hx1, hd1]
        cases best (·.needs.holdsAt c default) Offer.beats o.offers with
        | none =>
          cases x.needs.holds c <;> cases o.domain.holds c <;> cases dealable.testBit i <;> simp [hx]
        | some b => simp
      · simp only [hx, Bool.false_eq_true, ite_false, hPicked, hB]
        cases best (·.needs.holdsAt c default) Offer.beats o.offers with
        | none => cases x.needs.holds c && o.domain.holds c && dealable.testBit i <;> simp [hx]
        | some b => simp

/-- The hands that show each call at a position with offers `o`: off masks
where the offers are plain, else class by class. -/
def shownBy (o : Offers) (dealable holdable : Nat) : Call → Nat :=
  if o.plain then shownPlain o dealable else shownOf (callsInShared o dealable holdable)

theorem shownBy_eq (o : Offers) (dealable holdable : Nat) (call : Call) :
    shownBy o dealable holdable call = shownIn o dealable holdable call := by
  unfold shownBy
  split
  · exact shownPlain_eq o dealable holdable call (by assumption)
  · rw [shownOf, callsInShared_contains, ← shownOf]
    exact shownOf_callsIn o dealable holdable call

/-- The hands that show `call` at `s`: those that choose it, projected onto
their classes where the offers ask where honours are. -/
def shown (sys : System) (s : State) (call : Call) : Nat :=
  shownIn (sys.offersAt s) s.dealable s.holdable call

theorem testBit_shown (sys : System) (s : State) (call : Call) (i : Nat) :
    (sys.shown s call).testBit i =
      (decide (i < HandClass.all.size) &&
        showsAt (sys.offersAt s) (s.dealable.testBit i) (s.holdable.testBit i) call i) :=
  testBit_shownIn _ _ _ _ i

theorem pickClass_spec {o : Offers} {dealable : Bool} {c : HandClass} {p : Placement}
    {x : Offer} (h : pickClass o dealable c p = some x) :
    (x ∈ o.offers ∧ x.needs.holdsAt c p = true ∧
        ∀ y ∈ o.offers, y.needs.holdsAt c p = true → y.beats x = false) ∨
      ((∀ y ∈ o.offers, y.needs.holdsAt c p = false) ∧ o.catchAll = some x ∧
        x.needs.holdsAt c p = true ∧ o.domain.holdsAt c p = true ∧ dealable = true) := by
  unfold pickClass at h
  cases hb : best (·.needs.holdsAt c p) Offer.beats o.offers with
  | some a =>
    rw [hb, Option.some_or] at h
    cases h
    exact Or.inl (best_some Offer.beats_irrefl Offer.beats_trans hb)
  | none =>
    rw [hb, Option.none_or, Option.filter_eq_some_iff] at h
    obtain ⟨h1, h2⟩ := h
    simp only [Bool.and_eq_true] at h2
    exact Or.inr ⟨best_none Offer.beats_irrefl Offer.beats_trans hb, h1, h2.1.1, h2.1.2, h2.2⟩

theorem pick_spec {o : Offers} {dealable : Bool} {i : Nat} {p : Placement} {x : Offer}
    (h : pick o dealable i p = some x) :
    ∃ c, HandClass.all[i]? = some c ∧
      ((x ∈ o.offers ∧ x.needs.holdsAt c p = true ∧
          ∀ y ∈ o.offers, y.needs.holdsAt c p = true → y.beats x = false) ∨
        ((∀ y ∈ o.offers, y.needs.holdsAt c p = false) ∧ o.catchAll = some x ∧
          x.needs.holdsAt c p = true ∧ o.domain.holdsAt c p = true ∧
          dealable = true)) := by
  obtain ⟨c, hc, hp⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨c, hc, pickClass_spec hp⟩

/-- Where no offer asks where honours are, two different calls show no hand in
common. (Where one does, a class two of whose placements choose different calls
shows both.) -/
theorem shown_disjoint (sys : System) (s : State) {a b : Call} (hab : a ≠ b)
    (plain : (sys.offersAt s).refined = false) :
    sys.shown s a &&& sys.shown s b = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, testBit_shown, testBit_shown, Nat.zero_testBit]
  simp only [showsAt, plain]
  cases pick (sys.offersAt s) (s.dealable.testBit i) i default with
  | none => simp
  | some x =>
    simp only [Option.any_some]
    by_cases h1 : x.call = a
    · subst h1; simp [hab]
    · simp [h1]

/-- The offer of `call` in `o`, if there is one. -/
def _root_.Bid.Offers.find (o : Offers) (call : Call) : Option Offer :=
  (o.offers.find? (·.call == call)).or (o.catchAll.filter (·.call == call))

/-- The offer of `call` at `s`, if the system makes it. -/
def offerFor (sys : System) (s : State) (call : Call) : Option Offer :=
  (sys.offersAt s).find call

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

/-- The state after `call`: `advanceIn` with the offers at `s` and the hands
each call shows there, which give the offer and the hands it shows (`offerFor`
and `shown` at `s`, `shownBy_eq`). -/
def advance (sys : System) (s : State) (call : Call) : State :=
  -- Passes only: nobody has opened, and the next seat is at the start again.
  -- A passed hand's later calls mean what an unpassed hand's do.
  if call == .pass && s.standing.isNone then
    { State.start s.seat.lho with leadingPasses := s.leadingPasses + 1 }
  else
    let holdable := s.holdable
    let offers := sys.offersWith s holdable
    advanceIn offers (shownBy offers holdable holdable) s call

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

/-- The state after `calls`, North dealing. Passes before the first bid are
left out: the opening position is the same after them. Every call is made by
`advance`, a call the system does not make there as well. -/
def replay (sys : System) (calls : List Call) : State :=
  (calls.dropWhile (· == .pass)).foldl sys.advance (State.start .north)

/-- The offer the system takes after `calls` holding a hand of class `c`, with
its honours at `p` (`pickAny`); none where it has no call for the hand. -/
def bidAfter (sys : System) (calls : List Call) (c : HandClass) (p : Placement) : Option Offer :=
  pickAny (sys.offersAt (sys.replay calls)) c p

/-- Where `choose` gives a call after `calls`, `bidAfter` gives the same. -/
theorem bidAfter_of_choose {sys : System} {calls : List Call} {i : Nat} {c : HandClass} {p : Placement}
    {x : Offer} (hc : HandClass.all[i]? = some c) (h : sys.choose (sys.replay calls) i p = some x) :
    sys.bidAfter calls c p = some x := by
  unfold choose pick at h
  rw [hc, Option.bind_some] at h
  exact pickAny_of_pickClass h

end System

end Bid
