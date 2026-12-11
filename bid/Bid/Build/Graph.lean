import Std.Data.HashMap
import Bid.Core
import Bid.Build.Shards
import Bid.Build.Check

/-!
# The compiled graph

In: a system. Out: its graph: a node for each call some hand makes at a
position, the nodes after it as children, the openings as roots.

The walk starts at the opening position and goes depth first, calls in the
order offered, the catch-all last. A position is worked out once for each
sharing key: the seat-relative shown hands, both sides' fits, suits, forces
and questions, the flags, the facts guards read (`SeatKey`, `SideKey`), and the
situation. A position met again with a key already worked out takes the same
children; one met while its key is still being worked out has none. A node is
one call at one key. The walk stops where the auction is over, where nobody
has opened, and at the system's depth.

What a position offers, and the states after its calls (`expansion`), is
worked out in a pool of tasks: each position is queued as soon as the one
before it is worked out, once per key and situation, and runs when a core is
free; the pool lets go of it once the walk has read it. The walk itself runs in one thread, reads each position's expansion from
its task, and makes the states after it from its own position, so the graph is
the one a walk in one thread builds.
-/

namespace Bid.Build

open Bid

/-- How many places clockwise from `a` `b` sits. -/
def steps (a b : Seat) : Nat := ((List.range 4).find? fun n => a.after n == b).getD 0

/-- What a call is: pass 0, bid 1, double 2, redouble 3. -/
def callKindIndex : Call → Nat
  | .pass => 0 | .bid _ => 1 | .double => 2 | .redouble => 3

def nonEmpty (t : String) : Option String := if t.isEmpty then none else some t

/-- A mask as a hash-map key, hashed once over all its bits. -/
structure MaskKey where
  mask : Nat
  hash : UInt64

def MaskKey.of (m : Nat) : MaskKey :=
  ⟨m, mixHash (m % 2305843009213693951).toUInt64 (m % 1152921504606846883).toUInt64⟩

instance : BEq MaskKey := ⟨fun a b => a.hash == b.hash && a.mask == b.mask⟩
instance : Hashable MaskKey := ⟨MaskKey.hash⟩

/-- What the key keeps of one seat. -/
structure SeatKey where
  calls : Nat
  competed : Nat
  partnerActedSince : Bool
  partnerBidSince : Bool
  partnerBidSinceCall : Bool
  ranFromDouble : Bool
  sinceOpening : Nat
  sincePartnerEntered : Nat
  lastBid : Option Bid
  lastCall : Option Nat
  lastBidTag : Option String
  deriving BEq, Hashable

/-- What the key keeps of one side; its first seat to act counted clockwise
from the seat to call. -/
structure SideKey where
  lastBid : Option Bid
  firstActor : Option Nat
  fit : Option Suit
  suits : List Suit
  force : Force
  asking : Option String
  deriving BEq, Hashable

/-- The sharing key of a position. Seats are counted from the seat to call;
`shown` holds each seat's shown hands. -/
structure Key where
  side : Side
  standing : Option (Bid × Bool)
  doubled : Doubled
  trailingPasses : Nat
  shown : List MaskKey
  own : SideKey
  other : SideKey
  flags : List String
  opening : Option (Nat × Bid × Option String)
  seats : List SeatKey
  deriving BEq, Hashable

/-- The situation a position is in, for the key: the first tier's name,
domain and trump, and the second tier's name. -/
abbrev SituationKey := Option (String × String × String) × Option String

def situationKey (ts : List Situation) : SituationKey :=
  (ts.head?.map fun x => (x.name, x.domainText, x.trumpText), (ts[1]?).map (·.name))

/-- One node: the call, the rule that makes it and the hands it needs there,
whether it is the catch-all, its priority as written out, whose side makes it,
and its children. -/
structure Node where
  call : Call
  rule : Rule
  needs : Constraint
  catchAll : Bool
  priority : Int
  /-- Is its call made on the dealer's side? -/
  system : Bool
  children : Array Nat := #[]

/-- The nodes, the roots, how many times the walk met a position it had
already built and shared what it built there, and what the checks found
(`Bid.Build.Check`), each once. -/
structure Graph where
  nodes : Array Node := #[]
  roots : Array Nat := #[]
  shared : Nat := 0
  diagnostics : Array Diagnostic := #[]

def Graph.errors (g : Graph) : Array Diagnostic := g.diagnostics.filter (·.level == .error)
def Graph.warnings (g : Graph) : Array Diagnostic := g.diagnostics.filter (·.level == .warning)
def Graph.infos (g : Graph) : Array Diagnostic := g.diagnostics.filter (·.level == .info)

/-- One call at a position: the offer that makes it, whether it is the
catch-all, its priority as written out, and the hands it shows. -/
structure Item where
  offer : Offer
  catchAll : Bool
  priority : Int
  shown : Nat

/-- Where a position's expansion is looked up: its key and its situation. -/
abbrev Slot := Key × SituationKey

/-- A position the walk goes on to, with its tiers and slot. -/
structure Pos where
  state : State
  tiers : List Situation
  slot : Slot

/-- Where the walk goes after a call: nowhere, the auction being over or
nobody having opened; nowhere, the system's depth reached; or on to a
position. -/
inductive Next where
  | ends
  | capped
  | pos (p : Pos)

/-- What a position offers: every tier's offers, the calls some hand the seat
can hold makes, in order, where the walk goes after each, and what the checks
found there. It depends on the position only through its key and situation. -/
structure Expansion where
  offers : Offers
  items : Array Item
  nexts : Array Next := #[]
  /-- After each call: two situations of different sets that describe the
  position equally specifically, if any. -/
  ties : Array (List Diagnostic) := #[]
  checked : Checked := {}

instance : Nonempty Expansion := ⟨⟨{}, #[], #[], #[], {}⟩⟩

/-- The state after the call of `it`, at `s`. -/
def Expansion.next (ex : Expansion) (s : State) (it : Item) : State :=
  System.advanceIn ex.offers (fun _ => it.shown) s it.offer.call


/-- What the walk keeps as it goes: the graph, each node by key and call,
each slot's nodes, what it records for the checks, the positions it recorded
as gaps, and the diagnostics it has reported. -/
structure Walk where
  graph : Graph := {}
  nodeAt : Std.HashMap (Key × Call) Nat := {}
  done : Std.HashMap (Key × SituationKey) (Array Nat) := {}
  records : Records := {}
  gapAt : Std.HashSet Key := {}
  reported : Std.HashSet (String × String × String) := {}

/-- `d` at `path`, unless a diagnostic of its level, message and place has
been: a shared subtree would repeat it at every auction reaching it. -/
def Walk.report (w : Walk) (d : Diagnostic) : Walk :=
  let k := (d.level.name, d.message, d.loc)
  if w.reported.contains k then w
  else { w with reported := w.reported.insert k, graph.diagnostics := w.graph.diagnostics.push d }

/-- A position's checks, met at `path`. -/
def Walk.note (w : Walk) (c : Checked) (path : String) : Walk :=
  let w := c.diagnostics.foldl (fun w d => w.report { d with path }) w
  { w with records := w.records.note c path }

/-- A position reached at `path` where no call is made: a gap, unless no hand
the seat can be dealt reaches it, or it is one already recorded. -/
def Walk.gap (w : Walk) (p : Pos) (path : String) : Walk :=
  if p.state.dealable == 0 || w.gapAt.contains p.slot.1 then w
  else { w with gapAt := w.gapAt.insert p.slot.1,
                records.gaps := w.records.gaps.push { signature := gapSignature p.state, path } }

/-- The auction `path` followed by `call`. -/
def extend (path : String) (call : Call) : String :=
  if path.isEmpty then call.segment else path ++ "/" ++ call.segment

def seatKey (s : State) (seat : Seat) : SeatKey :=
  let f := s.facts seat
  { calls := f.calls, competed := f.competed, partnerActedSince := f.partnerActedSince,
    partnerBidSince := f.partnerBidSince, partnerBidSinceCall := f.partnerBidSinceCall,
    ranFromDouble := f.ranFromDouble, sinceOpening := f.sinceOpening,
    sincePartnerEntered := f.sincePartnerEntered.getD 0, lastBid := f.lastBid.map (·.1),
    lastCall := f.lastCall.map callKindIndex, lastBidTag := f.lastBid.bind (nonEmpty ·.2) }

def sideKey (s : State) (side : Side) : SideKey :=
  let f := s.sideFacts side
  { lastBid := f.lastBid, firstActor := f.firstActor.map (steps s.seat ·), fit := f.fit,
    suits := f.suits, force := f.force, asking := f.asking }

def key (s : State) : Key :=
  let seats := (List.range 4).map s.seat.after
  { side := s.seat.side
    standing := s.standing.map fun (b, by_) => (b, by_.side == s.seat.side)
    doubled := s.doubled
    trailingPasses := s.trailingPasses
    shown := seats.map fun x => MaskKey.of (s.facts x).shown
    own := sideKey s s.seat.side
    other := sideKey s s.seat.side.other
    flags := (s.flags.toArray.qsort (· < ·)).toList
    opening := s.opening.map fun (seat, b, tag) => (steps s.seat seat, b, nonEmpty tag)
    seats := seats.map (seatKey s) }

/-- Does the walk stop at `s`? -/
def stops (sys : System) (s : State) : Bool :=
  s.finished || (s.standing.isNone && s.depth > 0) || s.depth ≥ sys.maxDepth

/-- The expansion at `s`, whose tiers are `ts` and offers `o`: checked, with
`notices` what working out the offers noticed, unless none. -/
def expansionOf (s : State) (ts : List Situation) (o : Offers) (notices : Option (Array System.Notice)) :
    Expansion := Id.run do
  let holdable := s.holdable
  let shows := System.shownBy o holdable holdable
  let mut items := #[]
  for (x, isCatchAll) in o.offers.map (·, false) ++ o.catchAll.toList.map (·, true) do
    if shows x.call &&& holdable == 0 then continue
    let priority := if isCatchAll then x.rule.priority - tierStep * ((ts.length - 1 : Nat) : Int) * 2
      else x.rule.priority - tierStep * x.tier
    items := items.push { offer := x, catchAll := isCatchAll, priority, shown := shows x.call }
  return { offers := o, items, checked := (notices.map (check s ts o)).getD {} }

/-- The calls at `s`, whose tiers are `ts`: each call some hand the seat can
hold makes there, with the hands it shows; and what the checks find there. -/
def expansion (s : State) (ts : List Situation) : Expansion :=
  let (o, notices) := System.offersNoting s ts s.holdable (Thunk.mk fun _ => s.partnerBounds)
  expansionOf s ts o (some notices)

/-- How many worked-out expansions the walk has not read yet the pool may
hold before its workers stop queueing the positions after theirs; past it, the
walk queues the positions after each one it reads. More keeps more cores busy, and
holds more memory. -/
def maxUnread : Nat := 100000

/-- How many calls ahead of each position the walk reads the pool works out
the positions after it, past `maxUnread`: the pool's own queueing runs ahead
breadth first, and the walk reads depth first. -/
def lookahead : Nat := 3

/-- A slot's expansion, as a task, and how many calls past it the positions
after it are queued. -/
structure Queued where
  task : Task Expansion
  ahead : Nat

/-- What queueing a slot found: it was not queued; it was, less far ahead;
or it was, as far ahead or further. -/
inductive Queueing where
  | fresh
  | further (t : Task Expansion)
  | known (t : Task Expansion)

/-- The pool: each slot's expansion, as a task, and how far ahead it is
queued; one copy of each mask a key holds, which every key with that mask
shares; and how many worked-out expansions the walk has not read. -/
structure Pool where
  expansions : Shards Slot Queued
  masks : Shards MaskKey MaskKey
  unread : IO.Ref Nat

def Pool.new : IO Pool := return ⟨← Shards.new, ← Shards.new, ← IO.mkRef 0⟩

/-- `key s`, its masks the pool's copies. -/
def Pool.key (pool : Pool) (s : State) : IO Key := do
  let k := Build.key s
  return { k with shown := ← k.shown.mapM fun m => return (← pool.masks.getOrPut m fun _ => m).1 }

/-- Drops the expansion of `slot` once the walk has read it, keeping that it
was queued. -/
def Pool.release (pool : Pool) (slot : Slot) : IO Unit := do
  pool.expansions.set slot { task := Task.pure ⟨{}, #[], #[], #[], {}⟩, ahead := lookahead }
  pool.unread.modify (· - 1)

/-- The most specific situations of one kind (fallback or not) whose guards
hold at `s`, from different sets: if two or more, the problem. -/
def tieOf (d : Dispatch) (values : Array (Thunk Bool)) (fallback : Bool) : Option Diagnostic := Id.run do
  let mut best : Array Situation := #[]
  for (x, is) in d.situations do
    if x.fallback != fallback then continue
    if let some b := best[0]? then
      if x.specificity < b.specificity then break
    if is.all (held values) && !best.any (·.source == x.source) then best := best.push x
  let some second := best[1]? | return none
  return some { level := .error, loc := second.source
                message := "two situations match this position equally specifically",
                hint := s!"ambiguous between: {" / ".intercalate (best.toList.map (·.guardText))}\n         add a condition to one so the compiler has a reason to prefer it" }

/-- Situations that describe `s` equally specifically: among those the
position can be in, and among the fallbacks, where those are consulted. -/
def tieAt (d : Dispatch) (s : State) : List Diagnostic :=
  if s.finished || s.depth == 0 then []
  else
    let values := d.at s
    let specific := System.mostSpecificIn d values false
    let first := if specific.isSome then tieOf d values false else none
    let general := if specific.all (·.isPartial) then tieOf d values true else none
    first.toList ++ general.toList

/-- Where the walk goes at `s`. -/
def Next.of (sys : System) (d : Dispatch) (pool : Pool) (s : State) : IO Next := do
  if s.finished || (s.standing.isNone && s.depth > 0) then return .ends
  if s.depth ≥ sys.maxDepth then return .capped
  let ts := sys.tiersIn d s
  return .pos ⟨s, ts, (← pool.key s, situationKey ts)⟩

/-- The expansion of `p`: queued in the pool if no position of its slot has
been, with the positions after it worked out alongside, and queued in turn
while the walk has fewer than `maxUnread` to read, or `ahead` more calls deep
past it. A slot queued before, less far ahead, queues the positions after it
again once its expansion is worked out. -/
partial def queue (sys : System) (d : Dispatch) (pool : Pool) (p : Pos) (ahead : Nat := 0) :
    IO (Task Expansion) := do
  let promise ← IO.Promise.new
  let t := promise.result!
  let found : Queueing ← pool.expansions.update p.slot fun
    | none => ({ task := t, ahead }, Queueing.fresh)
    | some q => if ahead > q.ahead then ({ q with ahead }, Queueing.further q.task) else (q, Queueing.known q.task)
  match found with
  | .known t => return t
  | .further t =>
    discard <| IO.mapTask (t := t) fun ex => do
      for n in ex.nexts do
        if let .pos n := n then discard <| queue sys d pool n (ahead - 1)
    return t
  | .fresh =>
    -- The expansion is a task of its own, so that it is worked out in the pool:
    -- a pure value inside `IO.asTask` can be computed before the task starts.
    let worked := Task.spawn fun _ => expansion p.state p.tiers
    discard <| IO.mapTask (t := worked) fun ex => do
      let afters := ex.items.map (ex.next p.state ·)
      let nexts ← afters.mapM (Next.of sys d pool ·)
      promise.resolve { ex with nexts, ties := afters.map (tieAt d) }
      let unread ← pool.unread.modifyGet fun n => (n + 1, n + 1)
      if unread < maxUnread || ahead > 0 then
        for n in nexts do
          if let .pos n := n then discard <| queue sys d pool n (ahead - 1)
  return t

mutual

/-- The nodes for the calls of `ex`, at a position whose key is `k`, reached
by the auction `path`. -/
partial def nodes (sys : System) (d : Dispatch) (pool : Pool) (w : IO.Ref Walk) (k : Key) (path : String)
    (ex : Expansion) : IO (Array Nat) := do
  let mut ids := #[]
  for it in ex.items, p in ex.nexts, tie in ex.ties do
    let node : Node := { call := it.offer.call, rule := it.offer.rule, needs := it.offer.needs,
                         catchAll := it.catchAll, priority := it.priority, system := k.side == .northSouth }
    let i ← w.modifyGet fun st =>
      match st.nodeAt[(k, node.call)]? with
      | some i => (i, { st with graph := { st.graph with nodes := st.graph.nodes.set! i node } })
      | none =>
        let i := st.graph.nodes.size
        (i, { st with graph := { st.graph with nodes := st.graph.nodes.push node },
                      nodeAt := st.nodeAt.insert (k, node.call) i })
    let after := extend path it.offer.call
    for t in tie do w.modify (·.report { t with path := after })
    let children ← match p with
      | .pos p => walk sys d pool w p after
      | .capped => do
        w.modify fun st =>
          let r := st.records
          { st with records := { r with capped := r.capped + 1,
                                        firstCapped := if r.capped == 0 then after else r.firstCapped } }
        pure #[]
      | .ends => pure #[]
    w.modify fun st =>
      let nodes := st.graph.nodes.modify i (fun n => { n with children })
      { st with graph := { st.graph with nodes } }
    ids := ids.push i
  return ids

/-- The nodes at `p`, reached by the auction `path`, worked out once per slot;
its checks noted the first time. -/
partial def walk (sys : System) (d : Dispatch) (pool : Pool) (w : IO.Ref Walk) (p : Pos) (path : String) :
    IO (Array Nat) := do
  if let some ids := (← w.get).done[p.slot]? then
    w.modify fun st =>
      let st := { st with graph.shared := st.graph.shared + 1 }
      if ids.isEmpty then st.gap p path else st
    return ids
  w.modify fun st => { st with done := st.done.insert p.slot #[] }
  let ex := (← queue sys d pool p).get
  pool.release p.slot
  -- The positions after this one, queued `lookahead` calls deep, are worked
  -- out while the walk goes down the first.
  for n in ex.nexts do
    if let .pos n := n then discard <| queue sys d pool n lookahead
  w.modify (·.note ex.checked path)
  let ids ← nodes sys d pool w p.slot.1 path ex
  w.modify fun st =>
    let st := { st with done := st.done.insert p.slot ids }
    if ids.isEmpty then st.gap p path else st
  return ids

end

/-- The graph of `sys`, North dealing. Situations are found by dispatch
(`System.tiersIn_eq`). -/
def build (sys : System) : IO Graph := do
  let d := Dispatch.of sys.situations
  let pool ← Pool.new
  let w ← IO.mkRef ({} : Walk)
  let s := State.start .north
  let ts := sys.tiersIn d s
  let root : Pos := ⟨s, ts, (← pool.key s, situationKey ts)⟩
  let ex := (← queue sys d pool root).get
  w.modify (·.note ex.checked "")
  let roots ← nodes sys d pool w root.slot.1 "" ex
  let st ← w.get
  let st := (st.records.report sys.maxDepth).foldl Walk.report st
  return { st.graph with roots }

/-- Each node's number in walk order: depth first from the roots, each node
before its children, children in order, a shared node numbered where the walk
first meets it. -/
def Graph.walkOrder (g : Graph) : Array Nat × Array (Option Nat) := Id.run do
  let mut order := #[]
  let mut number : Array (Option Nat) := Array.replicate g.nodes.size none
  let mut stack := g.roots.toList
  while true do
    match stack with
    | [] => break
    | i :: rest =>
      stack := rest
      if number[i]!.isSome then continue
      number := number.set! i (some order.size)
      order := order.push i
      stack := ((g.nodes[i]?.map (·.children)).getD #[]).toList ++ stack
  return (order, number)

end Bid.Build
