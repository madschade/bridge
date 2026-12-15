import Std.Data.HashMap
import Bid.Core
import Bid.Build.When
import Bid.Surface.Syntax

/-!
# The checks

In: a position's offers, the situations they come from, and the hands the
seat can hold. Out: what is wrong there (`Diagnostic`s), and what the walk
records of it for the end of the run (`Checked`); at the end, the records
reported (`Records.report`). The checks and their words are the Python
`bidc`'s:

- `cover`: every hand that can reach a position its set says `cover` at gets a
  call; without `cover`, the hands left are recorded (`Checked.left`).
- An `else` with needs of its own is exactly the hands its tier's other rules
  leave: none unclaimed, none shared with a rule of its priority or below.
- Two calls of equal priority that some hand fits both are an overlap.
- A rule whose call an earlier rule of its set offers, or that no hand meets.
- Whether each rule is chosen by some hand somewhere, and each bare `else`
  needed somewhere; positions with no rule (gaps) and positions cut at the
  system's depth.

A position whose offers ask where honours are is checked over its refined
universe (`Universe`): each class the seat can hold, split by placement.
-/

namespace Bid.Build

open Bid

inductive Level where
  | error | warning | info
  deriving BEq, Hashable

def Level.name : Level → String
  | .error => "error" | .warning => "warning" | .info => "info"

/-- One thing the compiler reports: how bad, what, where it is written, an
auction reaching it, and what to do. -/
structure Diagnostic where
  level : Level
  message : String
  loc : String := ""
  path : String := ""
  hint : String := ""

def Diagnostic.render (d : Diagnostic) : String :=
  (if d.loc.isEmpty then "" else d.loc ++ ": ") ++ d.level.name ++ ": " ++ d.message ++
    (if d.path.isEmpty then "" else "\n     at: " ++ d.path) ++
    (if d.hint.isEmpty then "" else "\n   hint: " ++ d.hint)

/-- How many bits of `m` below `len` are set. -/
def popcount (m len : Nat) : Nat := (Mask.membersFast m len).size

/-- `a` less the bits of `b`. -/
def without (a b : Nat) : Nat := a ^^^ (a &&& b)



/-- A class as people read it: `5-3-3-2 15hcp 1A 2K`, spades first. -/
def _root_.Bid.HandClass.text (c : HandClass) : String :=
  s!"{c.shape.spades}-{c.shape.hearts}-{c.shape.diamonds}-{c.shape.clubs} {c.hcp}hcp {c.aces}A {c.kings}K"

/-- Is it a hand an author recognises: no void, 6 to 21 HCP, no suit past
seven? Examples are these when there are any. -/
def _root_.Bid.HandClass.ordinary (c : HandClass) : Bool := c.shortest ≥ 1 && 6 ≤ c.hcp && c.hcp ≤ 21 && c.longest ≤ 7


/-- Up to `limit` classes of `m`, as text: ordinary ones first. -/
def witnesses (m : Nat) (limit : Nat) : List String := Id.run do
  let mut found : Array HandClass := #[]
  let mut fallback : Array HandClass := #[]
  for i in Mask.membersFast m HandClass.all.size do
    let c := HandClass.all[i]!
    if c.ordinary then
      found := found.push c
      if found.size ≥ limit then break
    else if fallback.size < limit then fallback := fallback.push c
  return ((found ++ fallback).toList.take limit).map (·.text)

/-- A set of hands of a universe: classes whole, a bit each, and classes
split by placement, a bit for each placement (`Universe`). Over every class,
all are whole. -/
structure Hands where
  whole : Nat
  split : Nat := 0
  deriving BEq

instance : OfNat Hands 0 := ⟨⟨0, 0⟩⟩
instance : OrOp Hands := ⟨fun a b => ⟨a.whole ||| b.whole, a.split ||| b.split⟩⟩
instance : AndOp Hands := ⟨fun a b => ⟨a.whole &&& b.whole, a.split &&& b.split⟩⟩

/-- `a` less the hands of `b`. -/
def Hands.without (a b : Hands) : Hands := ⟨Build.without a.whole b.whole, Build.without a.split b.split⟩

/-- The universe a position is checked over: every class; or, where an offer
asks where honours are, the hands of the classes the seat can hold, each class
split by placement, in class order, then placement order. A class only some of
whose placements an offer could tell apart is kept split (`split`); every
other is kept whole, all its placements alike for every offer. -/
structure Universe where
  holdable : Option Nat := none
  split : Array (Nat × Array Placement) := #[]
  splitMask : Nat := 0

namespace Universe

/-- The classes of `holdable`, split by placement where the terms of `o` that
ask where honours are admit them. -/
def refined (holdable : Nat) (o : Offers) : Universe :=
  let asked := o.offers.foldl (init := 0) fun m x =>
    x.needs.terms.foldl (fun m t => if t.placed.isEmpty then m else m ||| t.fastMask) m
  let splitMask := asked &&& holdable
  { holdable := some holdable, splitMask
    split := (Mask.membersFast splitMask HandClass.all.size).map fun i => (i, (placements HandClass.all[i]!).toArray) }

/-- How many hands the split classes make. -/
def splitSize (u : Universe) : Nat := u.split.foldl (fun n (_, ps) => n + ps.size) 0

/-- The hands of `u` whose class is in `m`. -/
def lift (u : Universe) (m : Nat) : Hands :=
  match u.holdable with
  | none => ⟨m, 0⟩
  | some h =>
    let bits := Mask.toBits m HandClass.all.size
    ⟨without (m &&& h) u.splitMask,
      Mask.ofArray <| u.split.foldl (init := Array.mkEmpty u.splitSize) fun acc (i, ps) =>
        acc ++ Array.replicate ps.size (bits.getD i false)⟩

/-- The hands of `u` that meet `k`. In a split class, each term's classes are
read off its mask once, and only its bounds on where honours are per
placement. -/
def mask (u : Universe) (k : Constraint) : Hands :=
  match u.holdable with
  | none => ⟨k.fastMask, 0⟩
  | some h =>
    let n := HandClass.all.size
    let terms := k.terms.map fun t => (Mask.toBits t.fastMask n, t.placed)
    ⟨without (k.fastMask &&& h) u.splitMask,
      Mask.ofArray <| u.split.foldl (init := Array.mkEmpty u.splitSize) fun acc (i, ps) =>
        let held := terms.filter fun (bits, _) => bits.getD i false
        if held.isEmpty then acc ++ Array.replicate ps.size false
        else if held.any (·.2.isEmpty) then acc ++ Array.replicate ps.size true
        else ps.foldl (init := acc) fun acc p =>
          acc.push (held.any fun (_, placed) => placed.all fun (m, r) => r.contains (m.count p))⟩

/-- Each hand of `m`, in order, as its class and placement: a whole class's
placements all, a split class's those in `m`. -/
def members (u : Universe) (m : Hands) : List (HandClass × Placement) :=
  let whole := (Mask.membersFast m.whole HandClass.all.size).toList.map fun i =>
    (i, (placements HandClass.all[i]!))
  let fine := (u.split.toList.foldl (init := ([], 0)) fun (acc, at_) (i, ps) =>
      let held := ps.toList.zipIdx.filter fun (_, k) => m.split.testBit (at_ + k)
      (if held.isEmpty then acc else acc ++ [(i, held.map (·.1))], at_ + ps.size)).1
  let classes := (whole ++ fine).mergeSort fun a b => a.1 ≤ b.1
  classes.flatMap fun (i, ps) => ps.map (HandClass.all[i]!, ·)

/-- How many hands `m` holds. -/
def count (u : Universe) (m : Hands) : Nat :=
  match u.holdable with
  | none => popcount m.whole HandClass.all.size
  | some _ =>
    (Mask.membersFast m.whole HandClass.all.size).foldl (fun n i => n + (placements HandClass.all[i]!).length)
      (popcount m.split u.splitSize)

/-- A refined hand as text: its class, then the honours each suit holds,
spades first. -/
def describe (c : HandClass) (p : Placement) : String :=
  let suits := [Suit.spades, .hearts, .diamonds, .clubs].filterMap fun s =>
    let held := p.get s
    let h := (if held &&& Held.ace != 0 then "A" else "") ++ (if held &&& Held.king != 0 then "K" else "") ++
      (if held &&& Held.queen != 0 then "Q" else "")
    if h.isEmpty then none else some s!"{s.letter}:{h}"
  s!"{c.text} ({if suits.isEmpty then "no A/K/Q" else " ".intercalate suits})"

/-- Up to `limit` hands of `m`, as text: over every class, ordinary ones
first; refined, the first ones. -/
def witnesses (u : Universe) (m : Hands) (limit : Nat := 3) : List String :=
  match u.holdable with
  | none => Build.witnesses m.whole limit
  | some _ => ((u.members m).take limit).map fun (c, p) => describe c p

end Universe

/-- A range as rules write it: `12-14`, `5+`, `<=3`. -/
def rangeText (r : Range) : String :=
  match r.min, r.max with
  | some a, some b => if a == b then toString a else s!"{a}-{b}"
  | some a, none => s!"{a}+"
  | none, some b => s!"<={b}"
  | none, none => "any"

def quantityLabel : Quantity → String
  | .metric .hcp => "hcp" | .metric .totalPoints => "tp"
  | .metric (.supportPoints t) => s!"sp({t.letter})" | .metric .ruleOf20 => "r20"
  | .metric (.length s) => s!"{s.letter}" | .metric .shortness => "short"
  | .metric .doubletons => "doubletons" | .metric .aces => "aces" | .metric .kings => "kings"
  | .metric .queensJacks => "qj" | .placed (.top s) => s!"top {s.letter}"
  | .placed (.ak s) => s!"ak {s.letter}" | .placed (.sideAk t) => s!"side-ak({t.letter})"
  | .longer l => longerText l | .note n => s!"\"{n}\""

/-- A term's atoms as text, each quantity's ranges intersected, in metric
order, then by suit, as `bidc` keeps them; then its comparisons and notes,
each once; none if two ranges on one quantity do not meet. -/
def termText (t : Term) : Option String := do
  let ranged := (t.bounds.map fun b => (Quantity.metric b.metric, b.range)) ++
    t.placed.map fun (p, r) => (Quantity.placed p, r)
  let mut merged : List (Quantity × Range) := []
  for (q, r) in ranged do
    match merged.lookup q with
    | none => merged := merged ++ [(q, r)]
    | some held =>
      let m ← Range.meet held r
      merged := merged.map fun (q', r') => if q' == q then (q', m) else (q', r')
  let ordered := merged.mergeSort fun a b => !placeLt b.1.place a.1.place
  let parts := ordered.map (fun (q, r) => s!"{quantityLabel q} {rangeText r}") ++
    (dedupe t.longer).map (quantityLabel ∘ .longer) ++ (dedupe t.notes).map (quantityLabel ∘ .note)
  return if parts.isEmpty then "any" else ", ".intercalate parts

/-- A constraint as text: its terms joined by `|`, a term whose ranges do not
meet left out; `never` if none is left. -/
def constraintText (k : Constraint) : String :=
  match k.terms.filterMap termText with
  | [] => "never"
  | ts => " | ".intercalate ts

/-- A rule met at a position: whether some hand chooses it there, and if not,
the higher-priority calls that take its hands. -/
structure Use where
  loc : String
  call : Call
  chosen : Bool
  takenBy : List String

/-- How many hands the report on sets without `cover` names for each. -/
def partialWitnesses : Nat := 2

/-- The hands a set without `cover` leaves without a call at a position. -/
structure Left where
  loc : String
  /-- Its guard as written, or its name. -/
  label : String
  /-- Examples of the hands, as `Universe.witnesses` names them. -/
  witnesses : Thunk (List String)

/-- What a position's checks found, its auction not yet known: the
diagnostics, the hands left without a call, the bare `else` and whether any
hand was left for it, and each rule met. -/
structure Checked where
  diagnostics : Array Diagnostic := #[]
  left : Option Left := none
  bareElse : Option (String × Call × Bool) := none
  uses : Array Use := #[]

/-- A call at a position as the checks see it: the offer, its priority as the
checks rank it, and its hands. -/
structure Match where
  offer : Offer
  priority : Int
  hands : Hands

/-- How far a tier's priorities sit below the tier before it. -/
def tierStep : Int := 1000

/-- The priority of the catch-all among tiers `ts`: below every tier's. -/
def catchAllPriority (x : Offer) (ts : List Situation) : Int :=
  x.rule.priority - tierStep * ((ts.length - 1 : Nat) : Int) * 2

/-- For each match, the hands of the matches of higher priority
(`has_takenAbove`). -/
def takenAbove (ms : Array Match) : Array Hands := Id.run do
  let order := (ms.toList.map (·.priority)).eraseDups.mergeSort (fun a b => a ≥ b)
  -- The union of each priority's matches, then of those above it.
  let mut above : List (Int × Hands) := []
  let mut acc : Hands := 0
  for p in order do
    above := above ++ [(p, acc)]
    acc := ms.foldl (fun a m => if m.priority == p then a ||| m.hands else a) acc
  return ms.map fun m => (above.lookup m.priority).getD 0

/-- Whether some hand of `holdable` fits match `m` and none of the hands
`above` that matches of higher priority take (`chosen_iff`). -/
def Match.chosen (m : Match) (above holdable : Hands) : Bool := m.hands.without above &&& holdable != 0

/-- The order of pairs of matches: by the first, then the second. -/
def pairOrder (x y : Nat × Nat × Hands) : Bool := x.1 < y.1 || (x.1 == y.1 && x.2.1 ≤ y.2.1)

/-- Each pair of matches of equal priority that some hand fits both, in order:
by the first, then the second (`mem_overlaps`, `overlaps_sorted`). -/
def overlaps (ms : Array Match) : Array (Nat × Nat × Hands) := Id.run do
  let mut unions : List (Int × Hands) := []
  let mut out : Array (Nat × Nat × Hands) := #[]
  for (b, j) in ms.toList.zipIdx do
    let u := (unions.lookup b.priority).getD 0
    if u &&& b.hands != 0 then
      for (a, i) in (ms.toList.take j).zipIdx do
        if a.priority == b.priority && a.hands &&& b.hands != 0 then out := out.push (i, j, a.hands &&& b.hands)
    unions := (b.priority, u ||| b.hands) :: unions.filter (·.1 != b.priority)
  return out.mergeSort pairOrder

/-- The hands of the matches of `tier` but the `k`th: those of priority not
above `p`, then those above (`has_siblings`). -/
def siblings (tier : Array Match) (k : Nat) (p : Int) : Hands × Hands := Id.run do
  let mut peers : Hands := 0
  let mut betters : Hands := 0
  for (o, j) in tier.toList.zipIdx do
    if j == k then continue
    if o.priority > p then betters := betters ||| o.hands else peers := peers ||| o.hands
  return (peers, betters)

/-- The hands of `left` that neither `m` nor its siblings `sib` take
(`has_elseUnclaimed`). -/
def elseUnclaimed (left : Hands) (m : Match) (sib : Hands × Hands) : Hands :=
  left.without (m.hands &&& left ||| sib.1 ||| sib.2)

/-- The hands of `left` that `m` and a sibling of priority not above it both
take (`has_elseAmbiguous`). -/
def elseAmbiguous (left : Hands) (m : Match) (sib : Hands × Hands) : Hands :=
  m.hands &&& left &&& sib.1

/-- The `else` rules with needs of their own among one tier's matches, against
the hands `left` the tiers above leave. -/
def checkElse (tier : Array Match) (left : Hands) (u : Universe) : Array Diagnostic := Id.run do
  let mut out := #[]
  for (m, k) in tier.toList.zipIdx do
    if !m.offer.rule.isElse then continue
    let sib := siblings tier k m.priority
    let unclaimed := elseUnclaimed left m sib
    let seg := m.offer.call.segment
    if unclaimed != 0 then
      out := out.push {
        level := .error, loc := m.offer.rule.loc,
        message := s!"`else` on {seg} is too narrow: {u.count unclaimed} hand class(es) match no call at all",
        hint := "unclaimed examples: " ++ ", ".intercalate (u.witnesses unclaimed) ++
          "\n         widen this rule, or add a sibling that claims them" }
    let ambiguous := elseAmbiguous left m sib
    if ambiguous != 0 then
      out := out.push {
        level := .error, loc := m.offer.rule.loc,
        message := s!"`else` on {seg} overlaps a sibling at the same priority on {u.count ambiguous} hand class(es)",
        hint := "overlapping examples: " ++ ", ".intercalate (u.witnesses ambiguous) ++
          "\n         narrow this rule, or give the sibling a higher `priority` so the matcher has a reason to prefer it" }
  return out

/-- What working out the offers noticed, as diagnostics. -/
def noticed : System.Notice → Diagnostic
  | .duplicate r c survivor =>
    {
      level := .warning, loc := r.loc,
      message := s!"{c.segment} already has a rule in this situation; this one is discarded",
      hint := s!"the surviving rule is at {survivor.loc}. A call means one thing per situation: combine them with `|` instead of writing two rules." }
  | .unreadable r _ (message, hint) => { level := .error, loc := r.loc, message, hint }
  | .unmeetable r c needs =>
    {
      level := .error, loc := r.loc, message := s!"{c.segment} has a rule no hand can satisfy",
      hint := s!"the rule reads: {constraintText needs}" }

/-- The universe a position with offers `o` is checked over, the seat able to
be dealt `dealable`. -/
def universeOf (dealable : Nat) (o : Offers) : Universe :=
  if o.refined then Universe.refined dealable o else {}

/-- The hands the deck allows and the first situation's domain admits, as
`check` reads them. -/
def reachableOf (dealable : Nat) (o : Offers) : Hands :=
  (universeOf dealable o).lift (dealable &&& o.domain.fastMask)

/-- Each offer's hands, as `check` reads them. -/
def masksOf (dealable : Nat) (o : Offers) : List Hands :=
  o.offers.map fun x => (universeOf dealable o).mask x.needs

/-- The hands of `reachable` no call takes, the offers taking `masks`: none
where a bare `else` takes what the offers leave. -/
def gapOf (o : Offers) (reachable : Hands) (masks : List Hands) : Hands :=
  if o.catchAll.isSome then 0 else reachable.without (masks.foldl (· ||| ·) 0)

/-- The hands no call takes at a position (`coverGap_ne_zero`). -/
def coverGap (dealable : Nat) (o : Offers) : Hands := gapOf o (reachableOf dealable o) (masksOf dealable o)

/-- Each offer at a position as `check` reads it: its priority as the checks
rank it, and its hands. -/
def offerMatches (dealable : Nat) (o : Offers) : Array Match :=
  (o.offers.zip (masksOf dealable o)).toArray.map fun (x, hands) =>
    { offer := x, priority := x.rule.priority - tierStep * x.tier, hands }

/-- The hands a bare `else` takes: those the deck allows that no offer does. -/
def elseGap (dealable : Nat) (o : Offers) : Hands :=
  (reachableOf dealable o).without ((masksOf dealable o).foldl (· ||| ·) 0)

/-- The offers as `check` reads them, and the bare `else` where it takes some
hand. -/
def matchesOf (dealable : Nat) (ts : List Situation) (o : Offers) : Array Match :=
  match o.catchAll with
  | some x =>
    if elseGap dealable o != 0 then
      (offerMatches dealable o).push { offer := x, priority := catchAllPriority x ts, hands := elseGap dealable o }
    else offerMatches dealable o
  | none => offerMatches dealable o

/-- Each match's use: whether some hand the seat can hold chooses it
(`chosen_iff`), and if not, the calls above it that take its hands. -/
def usesOf (ms : Array Match) (holdable : Hands) : Array Use :=
  let above := takenAbove ms
  (ms.toList.zipIdx.map fun (m, k) =>
    let chosen := m.chosen (above.getD k 0) holdable
    let takenBy := if chosen then [] else
      (ms.toList.filter fun o => o.priority > m.priority && o.hands &&& m.hands &&& holdable != 0).map
        (·.offer.call.segment)
    { loc := m.offer.rule.loc, call := m.offer.call, chosen, takenBy }).toArray

/-- The checks at a position whose seat to call can be dealt `dealable`
(`State.dealable`), whose tiers are `ts` and offers `o`, with what working out
the offers noticed. -/
def check (dealable : Nat) (ts : List Situation) (o : Offers) (notices : Array System.Notice) :
    Checked := Id.run do
  let diags := notices.map noticed
  let some first := ts.head? | return { diagnostics := diags }
  let u := universeOf dealable o
  let holdable := u.lift dealable
  let reachable := reachableOf dealable o
  let masks := masksOf dealable o
  let tiers := offerMatches dealable o
  let ms := matchesOf dealable ts o
  let bareElse := o.catchAll.map fun x => (x.rule.loc, x.call, elseGap dealable o != 0)
  let mut out : Checked := { diagnostics := diags }
  -- `cover` (`coverGap_ne_zero`)
  let gap := gapOf o reachable masks
  if gap != 0 then
    match (ts.take 2).find? (·.cover) with
    | none => out := { out with left := some { loc := first.source, witnesses := Thunk.mk fun _ => u.witnesses gap partialWitnesses,
                                                label := if first.guardText.isEmpty then first.name else first.guardText } }
    | some c =>
      out := { out with diagnostics := out.diagnostics.push {
        level := .error, loc := c.source,
        message := s!"`cover` fails in {c.kind} {Surface.quoted c.name}: {u.count gap} of {u.count reachable} reachable hand classes match no call here",
        hint := "uncovered examples: " ++ ", ".intercalate (u.witnesses gap) ++
          "\n         add a branch for them, or widen a range" } }
  -- `else`, tier by tier, over what the tiers above leave
  let mut left := reachable
  for t in [0:ts.length] do
    let tier := tiers.filter (·.offer.tier == t)
    out := { out with diagnostics := out.diagnostics ++ checkElse tier left u }
    left := left.without (tier.foldl (· ||| ·.hands) 0)
  -- overlaps at equal priority
  for (i, j, both) in overlaps ms do
    let some a := ms[i]? | continue
    let some b := ms[j]? | continue
    out := { out with diagnostics := out.diagnostics.push {
      level := .warning, loc := b.offer.rule.loc,
      message := s!"{a.offer.call.segment} and {b.offer.call.segment} both match {u.count both} hand class(es) at equal priority",
      hint := s!"example: {(u.witnesses both 1).headD ""}\n         the matcher would break the tie by file order; set `priority`, or narrow a range" } }
  return { out with bareElse, uses := usesOf ms holdable }

/-- The role of the seat to call, from its own side: `dealer` before anyone
opens; `opener` or `responder` on the side that opened; on the other side
`overcaller` until it acts, then `overcaller` for the seat that acted first
and `advancer` for its partner. -/
def role (s : State) : String :=
  match s.opening with
  | none => "dealer"
  | some (o, _, _) =>
    if o.side == s.seat.side then (if o == s.seat then "opener" else "responder")
    else match (s.sideFacts s.seat.side).firstActor with
      | none => "overcaller"
      | some a => if a == s.seat then "overcaller" else "advancer"

/-- What an `on` guard would have to say to describe a position:
`responder, contested, after a forcing call, with a fit, turn 2`. -/
def gapSignature (s : State) : String :=
  let own := s.sideFacts s.seat.side
  let bits := [role s] ++
    (if (s.sideFacts s.seat.side.other).firstActor.isSome then ["contested"] else []) ++
    (match own.force with
      | .forcing | .gameForcing => ["after a forcing call"]
      | .invitational => ["after an invitation"]
      | _ => []) ++
    (if own.fit.isSome then ["with a fit"] else []) ++
    [s!"turn {(s.facts s.seat).calls + 1}"]
  ", ".intercalate bits

/-- A position no situation describes: what an `on` guard would have to say
to describe it, and an auction reaching it. -/
structure Gap where
  signature : String
  path : String

/-- Where a rule was first met, whether some hand chose it anywhere, and if
not, what took its hands where it was first met. -/
structure RuleUse where
  call : Call
  path : String
  takenBy : List String
  chosen : Bool

/-- A set without `cover` that left some hands with no call: at how many
positions, the first, and the hands left there. -/
structure Partial where
  label : String
  positions : Nat
  path : String
  witnesses : Thunk (List String)

/-- What the walk records for the end of the run, each kept in the order first
met. -/
structure Records where
  gaps : Array Gap := #[]
  partials : Array (String × Partial) := #[]
  rules : Array (String × RuleUse) := #[]
  ruleAt : Std.HashMap String Nat := {}
  elses : Array (String × Call × String × Bool) := #[]
  elseAt : Std.HashMap String Nat := {}
  /-- How many positions the system's depth cut, and the first. -/
  capped : Nat := 0
  firstCapped : String := ""

namespace Records

/-- A set without `cover` that left hands at a position met at `path`. -/
def notePartial (r : Records) (path : String) : Option Left → Records
  | some l =>
    match r.partials.findIdx? (·.1 == l.loc) with
    | some i => { r with partials := r.partials.modify i fun (k, p) => (k, { p with positions := p.positions + 1 }) }
    | none => { r with partials := r.partials.push (l.loc, { label := l.label, positions := 1, path, witnesses := l.witnesses }) }
  | none => r

/-- A position's bare `else`, met at `path`: at `loc`, of `call`, and whether
some hand needs it there. -/
def noteElse (r : Records) (path : String) : Option (String × Call × Bool) → Records
  | some (loc, call, needed) =>
    match r.elseAt[loc]? with
    | some i => { r with elses := r.elses.modify i fun (l, c, p, n) => (l, c, p, n || needed) }
    | none => { r with elseAt := r.elseAt.insert loc r.elses.size, elses := r.elses.push (loc, call, path, needed) }
  | none => r

/-- A rule's use at a position met at `path`. -/
def noteUse (path : String) (r : Records) (use : Use) : Records :=
  match r.ruleAt[use.loc]? with
  | some i => if use.chosen then { r with rules := r.rules.modify i fun (l, u) => (l, { u with chosen := true }) } else r
  | none => { r with ruleAt := r.ruleAt.insert use.loc r.rules.size,
                     rules := r.rules.push (use.loc, { call := use.call, path, takenBy := use.takenBy, chosen := use.chosen }) }

/-- A position's checks, met at `path`. -/
def note (r : Records) (c : Checked) (path : String) : Records :=
  c.uses.foldl (noteUse path) ((r.notePartial path c.left).noteElse path c.bareElse)

/-- The report on the gaps: the situations still to write, those after a
forcing call first, then by how many positions each covers. -/
def gapReport (gaps : Array Gap) : String := Id.run do
  let mut groups : Array (String × Array String) := #[]
  for g in gaps do
    match groups.findIdx? (·.1 == g.signature) with
    | some i => groups := groups.modify i fun (s, ps) => (s, ps.push g.path)
    | none => groups := groups.push (g.signature, #[g.path])
  let rank (x : String × Array String) : Nat × Int :=
    (if (x.1.splitOn "forcing").length > 1 then 0 else 1, -(x.2.size : Int))
  let sorted := groups.toList.mergeSort fun a b => let (x, y) := (rank a, rank b); x.1 < y.1 || (x.1 == y.1 && x.2 ≤ y.2)
  let mut lines := #[s!"{gaps.size} position(s) have no rule ({groups.size} distinct situations to write)"]
  for (sig, paths) in sorted do
    lines := lines.push s!"       {padLeft (toString paths.size) 5}  {sig}"
    lines := lines.push s!"              e.g. {paths[0]!}"
  return "\n".intercalate lines.toList
where
  padLeft (s : String) (n : Nat) : String := String.ofList (List.replicate (n - s.length) ' ') ++ s

def partialReport (ps : Array (String × Partial)) : String := Id.run do
  let rows := ps.toList.mergeSort fun a b => a.2.positions ≥ b.2.positions
  let total := rows.foldl (· + ·.2.positions) 0
  let mut lines := #[s!"{total} position(s) leave some hands without a call ({rows.length} rule set(s) without `cover`)"]
  for (loc, p) in rows do
    lines := lines.push s!"       {gapReport.padLeft (toString p.positions) 5}  {loc}: {p.label}"
    lines := lines.push s!"              e.g. {p.path}: {", ".intercalate p.witnesses.get}"
  return "\n".intercalate lines.toList

/-- The rules some position offers and none chooses. -/
def neverChosen (r : Records) : List (String × RuleUse) := r.rules.toList.filter (!·.2.chosen)

/-- The bare `else`s some position has and none needs. -/
def neverNeeded (r : Records) : List (String × Call × String) :=
  (r.elses.toList.filter (!·.2.2.2)).map fun (l, c, p, _) => (l, c, p)

/-- The end-of-run diagnostics. -/
def report (r : Records) (maxDepth : Nat) : Array Diagnostic := Id.run do
  let mut out := #[]
  if !r.gaps.isEmpty then out := out.push { level := .warning, message := gapReport r.gaps }
  if !r.partials.isEmpty then out := out.push { level := .warning, message := partialReport r.partials }
  for (loc, u) in r.neverChosen do
    out := out.push {
      level := .warning, loc, path := u.path,
      message := s!"{u.call.segment} is never chosen anywhere it applies: a higher-priority call ({", ".intercalate u.takenBy}) takes every hand",
      hint := "raise its priority, or narrow the sibling" }
  for (loc, call, path) in r.neverNeeded do
    out := out.push {
      level := .warning, loc, path,
      message := s!"`else` on {call.segment} is unreachable everywhere it applies: the other rules always claim every hand",
      hint := "remove it, or narrow a sibling" }
  if r.capped > 0 then
    out := out.push {
                      level := .info, message := s!"{r.capped} position(s) stopped at max-depth {maxDepth}",
                      hint := s!"first: {r.firstCapped}" }
  return out

end Records

end Bid.Build
