import Bid.Cli.Args
import Bid.Cli.Common
import Bid.Cli.Conform

/-!
`bidc explain` and `bidc stats`.

`explain [auction]`: in, a system and an auction (`1H-P-1S`, `1H/P/1S`, or
none for the opening position); out, the last call's meaning, then the calls
the system makes next, each with its `when`, and the situations they come from.
Only the positions along the auction are worked out.

`stats`: in, a system; out, the size and shape of its graph: its nodes by
side, the subtrees shared, the roots, the nodes by depth, and how many of the
auctions it starts it plays through to a legal end.
-/

namespace Bid.Cli

open Bid Bid.Surface Bid.Build

/-- Does an auction of these calls end there: three passes after a bid, or
four passes? -/
def auctionOver (calls : List Call) : Bool :=
  let trailing := (calls.reverse.takeWhile (· == .pass)).length
  if calls.any (· != .pass) then trailing ≥ 3 else trailing ≥ 4

/-- `s` padded with spaces to `n` characters. -/
def padRight (s : String) (n : Nat) : String := s ++ String.ofList (List.replicate (n - s.length) ' ')

/-- A call's `when` as `explain` prints it; none for a catch-all, and for a
rule that asks nothing. -/
def whenText (catchAll : Bool) (needs : Constraint) : Option String :=
  if catchAll then none
  else match constraintText needs with
    | "any" => none
    | t => some t

/-- The calls of an auction as `explain` takes it: `-` or `/` between them,
`NT` or `N`. -/
def explainSegments (text : String) : String × List String :=
  let target := ((text.replace "-" "/").toUpper).replace "NT" "N"
  (target, (target.splitOn "/").filter (· ≠ ""))

def explainSpec : Spec := { values := ["--system"], positionals := 1 }

def cmdExplain (g : Global) (a : Given) : IO UInt32 := do
  let p := palette g.colour
  let (target, segs) := explainSegments (a.positionals.headD "")
  let dir ← oneSystem g (a.get? "--system")
  let (program, _) ← readSystem dir (← preludeDir)
  let (sys, _) ← liftParse (translate program)
  let d := Dispatch.of sys.situations
  -- Each call of the auction found among those the system makes.
  let mut r := Reached.at sys d (State.start .north) "" #[]
  let mut last : Option Build.Item := none
  let mut calls : List Call := []
  for seg in segs do
    let stopped := !calls.isEmpty && stops sys r.state
    let found := if stopped then none else r.expansion.get.items.find? (·.offer.call.segment == seg)
    let some it := found | do
      IO.println s!"{target}: not a call this system makes here."
      return 1
    let s := r.expansion.get.next r.state it
    r := Reached.at sys d s "" #[]
    last := some it
    calls := calls ++ [it.offer.call]
  if let some it := last then
    let m := it.offer.rule.meaning
    let display := if m.alias.isEmpty then callDisplay it.offer.call else m.alias
    IO.println s!"{p.bold}{target}{p.off}  {display}"
    if let some w := whenText it.catchAll it.offer.needs then IO.println s!"  when        {w}"
    for t in m.shows do IO.println s!"  shows       {t}"
    for t in m.denies do IO.println s!"  denies      {t}"
    if !m.why.isEmpty then IO.println s!"  why         {m.why}"
    if !m.convention.isEmpty then IO.println s!"  convention  {m.convention}"
    IO.println ""
  let next := if !calls.isEmpty && stops sys r.state then #[] else r.expansion.get.items
  if next.isEmpty then
    if !calls.isEmpty && auctionOver calls then
      IO.println s!"{p.dim}the auction ends here{p.off}"
    else
      IO.println s!"{p.yellow}no rule describes this position{p.off}"
      IO.println s!"{p.dim}the auction cannot legitimately end here, so this is a gap — `bidc check` lists it with the situation to write{p.off}"
    return 0
  IO.println s!"{p.bold}next calls{p.off} ({next.size}):"
  let opponent := r.state.seat.side != .northSouth
  for it in next do
    let m := it.offer.rule.meaning
    let display := if m.alias.isEmpty then callDisplay it.offer.call else m.alias
    let head := s!"  {if opponent then "·" else " "} {padRight it.offer.call.segment 3} {padRight display 22}"
    match whenText it.catchAll it.offer.needs with
    | some w => IO.println s!"{head} {w}"
    | none => IO.println (rtrim head)
  let situations := next.toList.filterMap fun it => r.tiers[it.offer.tier]?.map (·.source)
  for loc in (situations.filter (· ≠ "")).eraseDups.toArray.qsort (· < ·) do
    IO.println s!"{p.dim}situation   {loc}{p.off}"
  return 0

/-- Counted root to leaf over the graph: positions, once per path that reaches
them; root-to-leaf auctions; and those that reach a legal end, or the opening
position again. -/
structure PathTotals where
  positions : Nat := 0
  paths : Nat := 0
  finished : Nat := 0

instance : Add PathTotals := ⟨fun a b => ⟨a.positions + b.positions, a.paths + b.paths, a.finished + b.finished⟩⟩

/-- Each node's depth, by the first path the walk takes to it, and the path
totals of the graph: a node's subtree's worked out once, after its
children's, a leaf's by whether its first path ends the auction. -/
def shape (g : Graph) : Array Nat × PathTotals := Id.run do
  let n := g.nodes.size
  -- The first path to each node: its length, whether it holds a bid, and the
  -- passes it ends with; set from the first parent in walk order.
  let mut first : Array (Option (Nat × Bool × Nat)) := Array.replicate n none
  for r in g.roots do
    let some x := g.nodes[r]? | continue
    if first[r]!.isNone then
      first := first.set! r (some (1, x.call != .pass, if x.call == .pass then 1 else 0))
  let (order, _) := g.walkOrder
  for i in order do
    let some (d, bid, trailing) := first[i]! | continue
    for c in (g.nodes[i]?.map (·.children)).getD #[] do
      if first[c]!.isNone then
        let call := (g.nodes[c]?.map (·.call)).getD Call.pass
        first := first.set! c (some (d + 1, bid || call != .pass, if call == .pass then trailing + 1 else 0))
  -- Children before parents: depth first, each node after its children.
  let mut totals : Array (Option PathTotals) := Array.replicate n none
  let mut stack : List (Nat × Bool) := g.roots.toList.map (·, false)
  while true do
    let some (i, after) := stack.head? | break
    stack := stack.tail
    if totals[i]!.isSome then continue
    let kids := (g.nodes[i]?.map (·.children)).getD #[]
    if !after then
      stack := kids.toList.map (·, false) ++ (i, true) :: stack
      continue
    let t : PathTotals :=
      if kids.isEmpty then
        let (d, bid, trailing) := first[i]!.getD (0, false, 0)
        let over := if bid then trailing ≥ 3 else trailing ≥ 4
        let passesOnly := !bid && d < 4
        ⟨1, 1, if over || passesOnly then 1 else 0⟩
      else kids.foldl (fun t c => t + (totals[c]!.getD {})) ⟨1, 0, 0⟩
    totals := totals.set! i (some t)
  return (first.map fun f => (f.map (·.1)).getD 0, g.roots.foldl (fun t r => t + (totals[r]!.getD {})) {})

/-- `x` of `of` as a percentage, to one place. -/
def percent (x of : Nat) : String := if of == 0 then "0.0" else tenths (1000 * x / of + (if 1000 * x % of * 2 ≥ of then 1 else 0)) 10

def statsSpec : Spec := { values := ["--system"] }

def cmdStats (g : Global) (a : Given) : IO UInt32 := do
  let c ← compile (← oneSystem g (a.get? "--system"))
  let graph := c.graph
  let system := graph.nodes.foldl (fun k x => if x.system then k + 1 else k) 0
  let (depths, t) := shape graph
  let byDepth := depths.foldl (fun (m : Std.HashMap Nat Nat) d => m.insert d (m.getD d 0 + 1)) {}
  let rows := byDepth.toArray.qsort (·.1 < ·.1)
  IO.println s!"system        {c.program.systemId} — {c.program.name}"
  IO.println s!"distinct      {graph.nodes.size}"
  IO.println s!"  system      {system}"
  IO.println s!"  opponent    {graph.nodes.size - system}"
  IO.println s!"shared        {graph.shared} subtree reuses"
  IO.println s!"roots         {graph.roots.size}"
  IO.println ("depth         " ++ " ".intercalate (rows.toList.map fun (d, k) => s!"{d}:{k}"))
  IO.println ""
  IO.println s!"positions     {t.positions} (path-expanded; {graph.nodes.size} distinct)"
  IO.println s!"auctions      {t.paths} root-to-leaf"
  IO.println s!"  finished    {t.finished}  ({percent t.finished t.paths}%) reach a legal end (or the root again)"
  IO.println s!"  stop short  {t.paths - t.finished}  ({percent (t.paths - t.finished) t.paths}%) hit a position with no rule"
  return 0

end Bid.Cli
