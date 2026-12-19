import Bid.Cli.Args
import Bid.Cli.Common

/-!
`bidc conform`: each system's conformance cases, `systems/<id>/conformance/*.conf`,
judged against the system.

In: a system's directory. Out: for each case, whether the system does at its
auctions what the case says, and the reasons where it does not. A case names an
auction and states what the system does there:

    case negative double over a one-heart overcall
      ref     booklet: competitive bidding, negative doubles
      auction 1D 1H
      X shows S 4, hcp 6+
      1S present
      hand 4-3-3-3 9 -> X
      X forcing

`<call> shows <constraint>`: every hand that makes the call meets it.
`<call> absent | present`: the system does or does not make the call.
`hand S-H-D-C <hcp> -> <call>`: every class of that shape and HCP chooses the
call. `<call> forcing | game-forcing | invitational | not-forcing`: the force
the call leaves its side. `auction` (`-` or none for the opening position) and
`trump` hold for the lines below them; `ref` names the source; `known <reason>`
marks a recorded deviation, reported without failing. `include <system>`, with
`except <title>` lines beneath, runs another system's cases.

Only the positions along a case's auction are worked out. A case also fails on
an error the compiler reports at a position on the way, or at the position; and
at the position, on a tie between situations after one of its calls.
-/

namespace Bid.Cli

open Bid Bid.Surface Bid.Build

/-- A line of a case: the auction and trump in force above it, its line number
and its text. -/
structure Expect where
  auction : List String
  trump : Option String
  line : Nat
  text : String

structure Case where
  title : String
  loc : Loc
  auction : List String := []
  trump : Option String := none
  ref : String := ""
  known : String := ""
  expects : Array Expect := #[]

/-- Another system's cases, less those whose titles `excepts` names. -/
structure Include where
  system : String
  loc : Loc
  excepts : Array (String × Loc) := #[]

/-- What a case's file holds next. -/
inductive Block where
  | case (c : Case)
  | include (i : Include)

/-- The calls of an auction as a case writes it: by space or `/`, `NT` or `N`;
none for `-`. -/
def segments (text : String) : List String :=
  let t := trim text
  if t.isEmpty || t == "-" then []
  else ((((t.replace " " "/").replace "NT" "N").toUpper).splitOn "/").filter (· ≠ "")

/-- `s` without the white space it ends with. -/
def rtrim (s : String) : String := String.ofList (s.toList.reverse.dropWhile Char.isWhitespace).reverse

/-- `s` up to its first space, and the rest after it. -/
def splitWord (s : String) : String × String :=
  match s.splitOn " " with
  | w :: rest => (w, " ".intercalate rest)
  | [] => ("", "")

/-- The cases and includes of one `.conf` file, `name` as its places say. -/
def readConf (path : System.FilePath) (name : String) : IO (Array Case × Array Include) := do
  let mut blocks : Array Block := #[]
  let mut n := 0
  for raw in (← IO.FS.readFile path).splitOn "\n" do
    n := n + 1
    let raw := raw.replace "\r" ""
    let line := rtrim ((raw.splitOn "#").headD "")
    if (trim line).isEmpty then continue
    let loc : Loc := ⟨name, n⟩
    if !(raw.toList.headD ' ').isWhitespace then
      let (head, rest) := splitWord line
      if head == "case" && !(trim rest).isEmpty then
        blocks := blocks.push (.case { title := trim rest, loc })
      else if head == "include" && (words rest).length == 1 then
        blocks := blocks.push (.include { system := trim rest, loc })
      else failAt (some loc) "expected `case <title>` or `include <system>`"
      continue
    let some current := blocks.back? | failAt (some loc) "an indented line outside any `case`"
    let (word, rest) := splitWord (trim line)
    let rest := trim rest
    match current with
    | .include i =>
      if word != "except" || rest.isEmpty then failAt (some loc) "expected `except <case title>` under `include`"
      blocks := blocks.pop.push (.include { i with excepts := i.excepts.push (rest, loc) })
    | .case c =>
      let c := match word with
        | "auction" => { c with auction := segments rest }
        | "trump" => { c with trump := some rest.toUpper }
        | "ref" => { c with ref := rest }
        | "known" => { c with known := if rest.isEmpty then "known deviation" else rest }
        | _ => { c with expects := c.expects.push ⟨c.auction, c.trump, n, trim line⟩ }
      blocks := blocks.pop.push (.case c)
  return blocks.foldl (init := (#[], #[])) fun (cs, is) b => match b with
    | .case c => (cs.push c, is)
    | .include i => (cs, is.push i)

/-- Every `.conf` file under `dir`, at any depth, in path order. -/
partial def confFiles (dir : System.FilePath) : IO (Array System.FilePath) := do
  let mut out := #[]
  for e in ← dir.readDir do
    if ← e.path.isDir then out := out ++ (← confFiles e.path)
    else if e.path.extension == some "conf" then out := out.push e.path
  return out.qsort fun a b => a.components < b.components

/-- `path` relative to `root`, as a case's place names it. -/
def relativeTo (root path : System.FilePath) : String :=
  let r := root.components
  let p := path.components
  if r.isPrefixOf p then "/".intercalate (p.drop r.length) else path.toString

/-- Every case of the system at `dir`, in file order, the cases of each system
it includes in place of the `include`; places named from `root`. -/
partial def loadCases (dir root : System.FilePath) (chain : List String := []) : IO (Array Case) := do
  let conf := dir / "conformance"
  if !(← conf.isDir) then return #[]
  let name := systemName dir
  let mut out := #[]
  for f in ← confFiles conf do
    let (cases, includes) ← readConf f (relativeTo root f)
    out := out ++ cases
    for inc in includes do
      let some parent := dir.parent | continue
      let other := parent / inc.system
      if inc.system == name || chain.contains inc.system then
        failAt (some inc.loc) s!"{inc.system} includes itself"
      if !(← (other / "conformance").isDir) then
        failAt (some inc.loc) s!"no system {quoted inc.system} with conformance cases"
      let included ← loadCases other parent (chain ++ [name])
      for (title, loc) in inc.excepts do
        if !included.any (·.title == title) then
          failAt (some loc) s!"{inc.system} has no case {quoted title}"
      out := out ++ included.filter fun c => !inc.excepts.any (·.1 == c.title)
  return out

/-- A position worked out far enough to judge it: the state there, its calls,
and the errors the compiler reports on the way there and at it. -/
structure Position where
  state : State
  /-- None where the walk stops: the auction is over, or at the depth cap. -/
  expansion : Option Expansion
  errors : Array Diagnostic
  /-- For each call, the classes that choose it (`effective`). -/
  chosen : Thunk (List (String × Nat)) := Thunk.mk fun _ => []

def Position.items (p : Position) : Array Build.Item := (p.expansion.map (·.items)).getD #[]

/-- The errors of `ds`, each once, in order; `path` given to those without one. -/
def errorsOf (ds : Array Diagnostic) (path : String) : Array Diagnostic :=
  ds.filter (·.level == .error) |>.map fun d => if d.path.isEmpty then { d with path } else d

/-- The diagnostics of `ds`, without repeats of a level, message and place. -/
def distinct (ds : Array Diagnostic) : Array Diagnostic :=
  (ds.foldl (init := (#[], ([] : List (String × String × String)))) fun (out, seen) d =>
    let k := (d.level.name, d.message, d.loc)
    if seen.contains k then (out, seen) else (out.push d, k :: seen)).1

/-- The coarse classes with a hand in `m`. -/
def _root_.Bid.Build.Universe.project (u : Universe) (m : Hands) : Nat := Id.run do
  let bits := Mask.toBits m.split u.splitSize
  let mut classes := Array.replicate HandClass.all.size false
  let mut at_ := 0
  for (i, ps) in u.split do
    if (List.range ps.size).any fun k => bits.getD (at_ + k) false then classes := classes.set! i true
    at_ := at_ + ps.size
  return m.whole ||| Mask.ofArray classes

/-- For each call of `ex`, at a position whose seat to call can be
dealt `dealable`, highest priority first, the classes that choose it:
dealable there, inside its rule, and taken by no call of higher priority;
calls of equal priority each keep the hands they share. Worked out over the
refined universe where a call says where honours are, and given over classes.
A catch-all takes what is left: of its domain, or, refined, of every hand. -/
def effective (dealable : Nat) (ex : Expansion) : List (String × Nat) := Id.run do
  let refined := ex.items.any fun it => !it.catchAll && it.offer.needs.hasPlaced
  let u : Universe := if refined then Universe.refined dealable ex.offers else {}
  let held := u.lift dealable
  let claimedAll := ex.offers.offers.foldl (fun m x => m ||| x.needs.fastMask) 0
  let gap := without (dealable &&& ex.offers.domain.fastMask) claimedAll
  let ranked := ex.items.toList.mergeSort fun a b => a.priority ≥ b.priority
  let mut claimed : Hands := 0
  let mut out := []
  for tier in ranked.splitBy (·.priority == ·.priority) do
    let masks := tier.map fun it =>
      let m := if it.catchAll then (if refined then u.lift ((1 <<< HandClass.all.size) - 1) else ⟨gap, 0⟩) else u.mask it.offer.needs
      (it.offer.call.segment, (m &&& held).without claimed)
    for (_, m) in masks do claimed := claimed ||| m
    out := out ++ masks.map fun (seg, m) => (seg, if refined then u.project m else m.whole)
  return out

/-- A position the walk reaches along an auction: its state and tiers, the
auction as a path, the errors reported on the way there, and, worked out when
asked for, its offers with what working out them noticed, and its calls. -/
structure Reached where
  state : State
  tiers : List Situation
  path : String := ""
  errors : Array Diagnostic := #[]
  /-- The hands the seat to call can be dealt (`State.dealable`). -/
  dealable : Thunk Nat
  noting : Thunk (Offers × Array System.Notice)
  expansion : Thunk Expansion

/-- The position `s` with the system `sys` dispatched by `d`; its calls
worked out without the checks, which only the position a case asks about needs. -/
def Reached.at (sys : System) (d : Dispatch) (s : State) (path : String) (errors : Array Diagnostic) : Reached :=
  let tiers := sys.tiersIn d s
  let dealable := Thunk.mk fun _ => s.dealable
  let noting := Thunk.mk fun _ => System.offersNoting s tiers dealable.get (Thunk.mk fun _ => s.partnerBounds)
  { state := s, tiers, path, errors, dealable, noting
    expansion := Thunk.mk fun _ => expansionOf dealable.get tiers noting.get.1 none }

/-- What working out the offers at `r` reports. -/
def Reached.notices (r : Reached) : Array Diagnostic := errorsOf (r.noting.get.2.map noticed) r.path

/-- The position after the call `seg` at `r`, `made` the calls to it, or why
the system never reaches it: on the way, what working out the offers at `r`
reports, and a tie between situations after the call. -/
def Reached.step (sys : System) (d : Dispatch) (r : Reached) (made : List String) (seg : String) :
    Except String Reached := do
  let unreached := s!"the system never reaches this auction: {"/".intercalate (made ++ [seg])} is not a call it makes"
  if !made.isEmpty && stops sys r.state then throw unreached
  let ex := r.expansion.get
  let some it := ex.items.find? (·.offer.call.segment == seg) | throw unreached
  let s := ex.next r.state it
  let path := extend r.path it.offer.call
  return Reached.at sys d s path (r.errors ++ r.notices ++ errorsOf (tieAt d s).toArray path)

/-- The position from `r` after the calls `segs`: its errors, with the checks
at it and, past the opening, a tie after each of its calls. -/
def Reached.position (sys : System) (d : Dispatch) (r : Reached) (opening : Bool) : Position :=
  if !opening && stops sys r.state then { state := r.state, expansion := none, errors := distinct r.errors }
  else
    let (o, notices) := r.noting.get
    let ex := { r.expansion.get with checked := check r.dealable.get r.tiers o notices }
    let ties := if opening then #[] else
      ex.items.foldl (init := #[]) fun acc it =>
        acc ++ errorsOf (tieAt d (ex.next r.state it)).toArray (extend r.path it.offer.call)
    { state := r.state, expansion := some ex
      errors := distinct (r.errors ++ errorsOf ex.checked.diagnostics r.path ++ ties)
      chosen := Thunk.mk fun _ => effective r.dealable.get ex }

/-- A number as a case writes it. -/
def natOf (s : String) : Option Nat := s.toNat?

/-- Runs cases against one system, each position, and each step along an
auction, worked out once. -/
structure Runner where
  sys : System
  dispatch : Dispatch
  defs : List (String × Needs)
  /-- Each position along an auction, by its calls in reverse. -/
  reached : IO.Ref (Std.HashMap (List String) (Except String Reached))
  positions : IO.Ref (Std.HashMap (List String) (Except String Position))

/-- The position after the calls `rev`, last first. -/
def Runner.reach (r : Runner) : List String → IO (Except String Reached)
  | [] => return .ok (Reached.at r.sys r.dispatch (State.start .north) "" #[])
  | seg :: rest => do
    if let some x := (← r.reached.get)[seg :: rest]? then return x
    let x := match ← r.reach rest with
      | .error why => .error why
      | .ok prev => prev.step r.sys r.dispatch rest.reverse seg
    r.reached.modify (·.insert (seg :: rest) x)
    return x

def Runner.position (r : Runner) (segs : List String) : IO (Except String Position) := do
  if let some p := (← r.positions.get)[segs]? then return p
  let p := (← r.reach segs.reverse).map (·.position r.sys r.dispatch segs.isEmpty)
  r.positions.modify (·.insert segs p)
  return p

/-- What the forces a case can name allow. -/
def forceHolds (what : String) (f : Force) : Bool :=
  let forces := f == .forcing || f == .gameForcing || f == .asking
  match what with
  | "forcing" => forces
  | "game-forcing" => f == .gameForcing
  | "invitational" => f == .invitational
  | _ => !forces

def _root_.Bid.Force.word : Force → String
  | .none => "none" | .invitational => "invitational" | .forcing => "forcing"
  | .gameForcing => "game-forcing" | .signoff => "signoff" | .asking => "asking"

/-- Why `line`, read at `p` after `auction`, does not hold; empty if it does. -/
def Runner.judge (r : Runner) (auction : List String) (trump : Option String) (p : Position)
    (eff : List (String × Nat)) (line : String) : IO String := do
  let ws := words line
  if ws.head? == some "hand" then
    let parsed : Option (List Nat × Nat × String) := do
      let arrow ← ws.findIdx? (· == "->")
      let shape ← (ws[1]?.map (·.splitOn "-")) >>= (·.mapM natOf)
      if shape.length != 4 then none
      let hcp ← ws[2]? >>= natOf
      let want ← ws[arrow + 1]? >>= fun w => (segments w).head?
      return (shape, hcp, want)
    let some (shape, hcp, want) := parsed | return "expected `hand S-H-D-C <hcp> -> <call>`"
    let bits := HandClass.all.toList.zipIdx.foldl (init := 0) fun m (c, i) =>
      if [c.shape.spades, c.shape.hearts, c.shape.diamonds, c.shape.clubs] == shape && c.hcp == hcp
      then m ||| (1 <<< i) else m
    let chosen := eff.filter (·.2 &&& bits != 0) |>.map (·.1)
    if chosen.isEmpty then
      return if bits &&& p.state.dealable == 0 then "this hand cannot reach the position"
        else "no call here takes this hand"
    return if chosen == [want] then "" else s!"the system bids {", ".intercalate chosen}"
  let call := ((segments (ws.headD "")).headD "")
  let what := ws[1]?.getD ""
  let node := p.items.find? (·.offer.call.segment == call)
  if what == "absent" then return if node.isNone then "" else "the system makes it"
  if node.isNone then return "the system does not make this call here"
  if what == "present" then return ""
  if what == "shows" then
    let got := (eff.lookup call).getD 0
    if got == 0 then return "no hand that can reach here chooses it"
    let env : Surface.Env := { defs := r.defs, trump := trump.bind suitOf, totals := false }
    match parseNeeds (" ".intercalate (ws.drop 2)) env ⟨"", 0⟩ with
    | .error e => return e.message
    | .ok needs =>
      let want := (needs.resolve (Thunk.mk fun _ => p.state.partnerBounds)).fastMask
      let stray := without got want
      if stray == 0 then return ""
      return s!"also made with hands outside it, e.g. {", ".intercalate (Build.witnesses stray 3)}"
  if ["forcing", "game-forcing", "invitational", "not-forcing"].contains what then
    match ← r.position (auction ++ [call]) with
    | .error why => return why
    | .ok after =>
      let f := (after.state.sideFacts p.state.seat.side).force
      return if forceHolds what f then "" else s!"it leaves the force {f.word}"
  return s!"unknown expectation {quoted what}"

/-- The reasons `c` fails, empty if it passes. -/
def Runner.run (r : Runner) (c : Case) : IO (Array String) := do
  let mut failures := #[]
  let mut reported : List (List String) := []
  for e in c.expects do
    let pos ← r.position e.auction
    let msg ← match pos with
      | .error why => pure why
      | .ok p =>
        if !reported.contains e.auction then
          reported := e.auction :: reported
          for d in p.errors do
            let at_ := if d.path.isEmpty then "the opening" else d.path
            failures := failures.push s!"{e.line}: the compiler reports at {at_}: {d.message}"
        r.judge e.auction e.trump p p.chosen.get e.text
    if !msg.isEmpty then failures := failures.push s!"{e.line}: {e.text} — {msg}"
  return failures

def conformSpec : Spec := { values := ["--system"], flags := ["--verbose"], short := [("-v", "--verbose")] }

/-- Each system's cases, reported: a case neither passing nor `known` fails,
and so does a `known` case that passes. -/
def cmdConform (g : Global) (a : Given) : IO UInt32 := do
  let p := palette g.colour
  let systems ← match a.get? "--system" with
    | some id => pure [← oneSystem g (some id)]
    | none => discoverSystems g.src
  let mut bad := 0
  for dir in systems do
    let (program, _) ← readSystem dir (← preludeDir)
    let (sys, _) ← liftParse (translate program)
    let defs ← liftParse (resolveDefs program.defs)
    let runner : Runner := { sys, dispatch := Dispatch.of sys.situations, defs, reached := ← IO.mkRef {}, positions := ← IO.mkRef {} }
    let cases ← loadCases dir dir
    let name := systemName dir
    if cases.isEmpty then
      IO.println s!"{p.dim}{name}: no conformance cases{p.off}"
      continue
    let outcomes ← cases.mapM fun c => return (c, ← runner.run c)
    let passed := outcomes.filter fun (c, f) => f.isEmpty && c.known.isEmpty
    let known := outcomes.filter fun (c, f) => !f.isEmpty && !c.known.isEmpty
    let fixed := outcomes.filter fun (c, f) => f.isEmpty && !c.known.isEmpty
    let failed := outcomes.filter fun (c, f) => !f.isEmpty && c.known.isEmpty
    for (c, fs) in failed do
      IO.println s!"{p.red}FAIL{p.off}  {c.loc}  {c.title}"
      for f in fs do IO.println s!"        {f}"
    for (c, _) in known do
      IO.println s!"{p.yellow}KNOWN{p.off} {c.loc}  {c.title}  ({c.known})"
    for (c, _) in fixed do
      IO.println s!"{p.yellow}FIXED{p.off} {c.loc}  {c.title}: passes — remove its `known`"
    if a.has "--verbose" then
      for (c, _) in passed do
        IO.println s!"{p.dim}ok    {c.loc}  {c.title}{p.off}"
    IO.println s!"{p.bold}{name}{p.off}: {passed.size} passed, {failed.size} failed, {known.size} known, {fixed.size} fixed of {outcomes.size}"
    bad := bad + failed.size + fixed.size
  return if bad > 0 then 1 else 0

end Bid.Cli
