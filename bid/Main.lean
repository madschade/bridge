import Bid

/-!
# `bidc`, the command line

In: `bidc [--src <dir>] [--no-colour] [--jobs N] <command> ...`, as the Python
`bidc` takes it. Out: what the command prints, and its exit code: 0, 1 when it
failed, 2 when what was asked for is wrong (printed as `error: ...`).

Commands: `check`, `build` and `export` (`Bid.Cli.Export`); `conform` (`Bid.Cli.Conform`); `explain` and `stats` (`Bid.Cli.Explain`); `editor` (`Bid.Cli.Editor`). `debug <what> ...` prints
what the compiler's checks against the Python `bidc` compare: `dump`, `needs`,
`guards`, `explain` and `placements`.
-/

open Bid Bid.Surface Bid.Cli

/-- The calls in an auction written `1H-P-1S`. -/
def callsOf (auction : String) : Except String (List Call) :=
  (auction.splitOn "-").filter (· ≠ "") |>.mapM fun seg =>
    match parseCallPattern seg ⟨"auction", 0⟩ with
    | .ok (.fixed c) => .ok c
    | _ => .error s!"not a call: {seg}"

/-- The calls made at a position, given its offers, the calls each class makes
there (`callsIn`) and the hands the seat can hold: each call, and the classes
it shows (how many, and the sum of their indices). A call is left out when it
shows no hand the seat can hold. -/
def madeCalls (o : Offers) (calls : Array (List Call)) (holdable : Nat) : List (Call × Nat × Nat) := Id.run do
  let held := Mask.toBits holdable calls.size
  let mut out := []
  for x in o.offers ++ o.catchAll.toList do
    let (count, sum, anyHeld) := (List.range calls.size).foldl (init := (0, 0, false))
      fun (c, t, h) i =>
        if (calls.getD i []).contains x.call then (c + 1, t + i, h || held.getD i false)
        else (c, t, h)
    if anyHeld then out := out ++ [(x.call, count, sum)]
  return out

/-- The calls `sys` makes at `s`, and the classes each shows: how many, and
the sum of their indices. -/
def explainLines (sys : Bid.System) (s : State) : List String :=
  let holdable := s.holdable
  let o := sys.offersWith s holdable
  (madeCalls o (System.callsIn o holdable holdable) holdable).map fun (c, n, t) =>
    s!"{c.segment}|{n}|{t}"

/-- The state after `calls`, North dealing, starting from the deepest of
`known` (auctions and their states) that `calls` extends. -/
def stateAfter (sys : Bid.System) (known : List (List Call × State)) (calls : List Call) : State :=
  let from_ := known.foldl (init := (([] : List Call), State.start .north)) fun best (k, s) =>
    if k.length > best.1.length && k.isPrefixOf calls then (k, s) else best
  (calls.drop from_.1.length).foldl (fun s c => sys.advance s c) from_.2

/-- The comparison commands, `bidc debug ...`. -/
def debug (args : List String) : IO UInt32 := do
  match args with
  | ["dump", dir] =>
    try
      let p ← loadSystem dir
      IO.print p.dump
      return 0
    catch e =>
      IO.eprintln e
      return 1
  | ["needs", dir] =>
    -- Each fixed constraint a rule writes, and the classes it admits: how many,
    -- and the sum of their indices.
    try
      let p ← loadSystem dir
      let defs ← liftParse (resolveDefs p.defs)
      let sets := p.blocks.map (·.2) ++ p.root.toList ++ p.situations
      let mut seen : List String := []
      for rs in sets do
        let trump := suitOf rs.trump
        if rs.trump.contains '{' then continue
        for item in rs.items do
          match item with
          | .use .. => pure ()
          | .rule r =>
            let t := r.needs
            if t.contains '{' || t.contains "team" || seen.contains s!"{rs.trump}|{t}" then continue
            if ["top", "ak ", "side-ak"].any (t.contains ·) then continue
            seen := seen ++ [s!"{rs.trump}|{t}"]
            match parseNeeds t { defs, trump } r.loc with
            | .ok n =>
              let m := (n.resolve default).mask
              let (count, sum) := (List.range HandClass.all.size).foldl (init := (0, 0))
                fun (c, s) i => if m.testBit i then (c + 1, s + i) else (c, s)
              IO.println s!"{rs.trump}|{t}|{count}|{sum}"
            | .error e => IO.println s!"{rs.trump}|{t}|ERROR {e.message}"
      return 0
    catch e =>
      IO.eprintln e
      return 1
  | ["placements", step] =>
    -- Every `step`th class with no suit past nine cards: its placements, how
    -- many, and the sum of their codes.
    let step := step.toNat!
    for i in (List.range HandClass.all.size).filter (· % step == 0) do
      let c := HandClass.all[i]!
      if c.shape.toList.any (· > 9) then continue
      let ps := placements c
      let sum := (ps.map fun p => p.clubs + 8 * p.diamonds + 64 * p.hearts + 512 * p.spades).sum
      IO.println s!"{c.shape.spades}-{c.shape.hearts}-{c.shape.diamonds}-{c.shape.clubs} {c.hcp} {c.aces} {c.kings}|{ps.length}|{sum}"
    return 0
  | ["guards", dir] =>
    -- Every situation's guard and every rule's `if`, read; the ones that fail.
    try
      let p ← loadSystem dir
      let mut classes : List (String × CallClass) := []
      for c in p.classes do
        classes := classes ++ [(c.name, ← liftParse (parseClassBody c.body c.loc))]
      let env : GEnv := { conditions := p.conditions, classes }
      let mut ok := 0
      let mut bad := 0
      let sets := p.blocks.map (·.2) ++ p.root.toList ++ p.situations
      for rs in sets do
        if !rs.guard.isEmpty then
          match parseClauses env rs.guard rs.loc with
          | .ok _ => ok := ok + 1
          | .error e => bad := bad + 1; IO.println s!"{e}"
        for item in rs.items do
          if let .rule r := item then
            if !r.pattern.contains '{' then
              match parseCallPattern r.pattern r.loc with
              | .ok _ => ok := ok + 1
              | .error e => bad := bad + 1; IO.println s!"{e}"
            if !r.guard.isEmpty && !r.guard.contains '{' then
              match parseClauses env r.guard r.loc with
              | .ok _ => ok := ok + 1
              | .error e => bad := bad + 1; IO.println s!"{e}"
      IO.println s!"{ok} guards and calls read, {bad} failed"
      return if bad == 0 then 0 else 1
    catch e =>
      IO.eprintln e
      return 1
  | ["explain", dir, auction] =>
    -- One auction, or with `-`, one per line of input, each answer after a
    -- line `== <auction>`.
    try
      let p ← loadSystem dir
      let (sys, _) ← liftParse (translate p)
      let auctions ← if auction == "-" then do
          let stdin ← IO.getStdin
          let text ← stdin.readToEnd
          pure ((text.splitOn "\n").map trim |>.filter (· ≠ "") |>.map fun a => if a == "^" then "" else a)
        else pure [auction]
      -- Each auction's state is kept, so the next one starts from the
      -- longest of them it extends.
      let mut known : List (List Call × State) := []
      for a in auctions do
        if auction == "-" then IO.println s!"== {a}"
        match callsOf a with
        | .ok calls =>
          let s := stateAfter sys known calls
          known := (calls, s) :: known
          for l in explainLines sys s do IO.println l
        | .error e => IO.println s!"ERROR {e}"
      return 0
    catch e =>
      IO.eprintln e
      return 1
  | ["build", dir, outDir] =>
    -- The artifacts of one system, in `outDir`.
    try
      let p ← loadSystem dir
      let (sys, _) ← liftParse (translate p)
      let g ← Bid.Build.build sys
      let _ ← Bid.Build.writeAll outDir { id := p.systemId, name := p.name, summary := p.summary } g
      return 0
    catch e =>
      IO.eprintln e
      return 1
  | _ =>
    IO.eprintln "usage: bidc debug dump|needs|guards systems/<id> | bidc debug explain systems/<id> <auction> | bidc debug build systems/<id> <out-dir> | bidc debug placements <step>"
    return 2

def usage : String :=
  "usage: bidc [--src SRC] [--no-colour] [--jobs JOBS] {check,build,export,conform,explain,stats,bid,editor,debug} ..."

/-- The global options, and the words from the command on. -/
def globals (args : List String) (g : Global) : Except String (Global × List String) :=
  match args with
  | "--src" :: v :: rest => globals rest { g with src := v }
  | "--no-colour" :: rest => globals rest { g with colour := false }
  | "--jobs" :: v :: rest => match v.toNat? with
    | some n => globals rest { g with jobs := some n }
    | none => .error s!"argument --jobs: invalid int value: '{v}'"
  | w :: rest =>
    if w.startsWith "--src=" then globals rest { g with src := w.drop 6 |>.toString }
    else if w.startsWith "--jobs=" then
      match (w.drop 7).toString.toNat? with
      | some n => globals rest { g with jobs := some n }
      | none => .error s!"argument --jobs: invalid int value: '{(w.drop 7).toString}'"
    else .ok (g, w :: rest)
  | [] => .ok (g, [])

/-- The command's words read by its spec, or the problem with them. -/
def args (spec : Spec) (words : List String) : IO (Option Given) := do
  match parse spec words with
  | .ok a => return some a
  | .error e =>
    IO.eprintln s!"{usage}\nbidc: error: {e}"
    return none

def run (g : Global) : List String → IO UInt32
  | "export" :: rest => do
    let some a ← args exportSpec rest | return 2
    cmdExport g a
  | "build" :: rest => do
    let some a ← args buildSpec rest | return 2
    cmdBuild g a
  | "check" :: rest => do
    let some a ← args checkSpec rest | return 2
    cmdCheck g a
  | "conform" :: rest => do
    let some a ← args conformSpec rest | return 2
    cmdConform g a
  | "explain" :: rest => do
    let some a ← args explainSpec rest | return 2
    cmdExplain g a
  | "stats" :: rest => do
    let some a ← args statsSpec rest | return 2
    cmdStats g a
  | "bid" :: rest => do
    let some a ← args bidSpec rest | return 2
    cmdBid g a
  | "editor" :: "install" :: rest => do
    let some a ← args (editorSpec true) rest | return 2
    cmdEditorInstall a
  | "editor" :: "uninstall" :: rest => do
    let some a ← args (editorSpec false) rest | return 2
    cmdEditorUninstall a
  | "editor" :: w :: _ => do
    IO.eprintln s!"usage: bidc editor [-h] \{install,uninstall} ...\nbidc editor: error: argument editor_cmd: invalid choice: '{w}' (choose from install, uninstall)"
    return 2
  | ["editor"] => do
    IO.eprintln "usage: bidc editor [-h] {install,uninstall} ...\nbidc editor: error: the following arguments are required: editor_cmd"
    return 2
  | "debug" :: rest => debug rest
  | w :: _ => do
    IO.eprintln s!"{usage}\nbidc: error: argument command: invalid choice: '{w}' (choose from 'check', 'build', 'export', 'conform', 'explain', 'stats', 'bid', 'editor', 'debug')"
    return 2
  | [] => do
    IO.eprintln s!"{usage}\nbidc: error: the following arguments are required: command"
    return 2

def main (args : List String) : IO UInt32 := do
  let src := (← compilerRoot) / "systems"
  match globals args { src } with
  | .error e =>
    IO.eprintln s!"{usage}\nbidc: error: {e}"
    return 2
  | .ok (g, rest) =>
    -- What a command throws is a problem with the sources or with what was
    -- asked for, printed as written.
    try run g rest
    catch e =>
      IO.eprintln (toString e)
      return 2
