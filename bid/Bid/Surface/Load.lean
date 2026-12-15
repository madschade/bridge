import Bid.Surface.Decl

/-!
Reading a system from disk: every `.bid` file under `systems/<id>/`, in name
order, on top of the system it `extends`, with the modules it imports, and
then each `const` filled in where rules write `{name}`.

`loadSystem "systems/sayc"` reads `systems/sayc-booklet/` first, since `sayc`
extends it.
-/

namespace Bid.Surface

/-- Fill in `{k}` with `v` for each binding, and for a suit, `{k:name}` with its
word and `{k:sym}` with its symbol. A placeholder with no binding is left. -/
def subst (text : String) (bindings : List (String × String)) : String :=
  if !text.contains '{' then text
  else bindings.foldl (init := text) fun out (k, v) =>
    let named := match v with
      | "C" => some ("clubs", "♣") | "D" => some ("diamonds", "♦")
      | "H" => some ("hearts", "♥") | "S" => some ("spades", "♠")
      | _ => none
    let out := match named with
      | some (word, sym) =>
        replaceStr (replaceStr out ("{" ++ k ++ ":name}") word) ("{" ++ k ++ ":sym}") sym
      | none => out
    replaceStr out ("{" ++ k ++ "}") v

namespace CallRule

def fill (r : CallRule) (b : List (String × String)) : CallRule :=
  { r with
    pattern := subst r.pattern b
    needs := subst r.needs b
    shows := r.shows.map (subst · b)
    denies := r.denies.map (subst · b)
    why := subst r.why b
    instruction := subst r.instruction b
    alias := subst r.alias b
    tag := subst r.tag b
    priority := subst r.priority b
    guard := subst r.guard b
    asking := subst r.asking b
    agree := subst r.agree b
    sets := r.sets.map (subst · b) }

end CallRule

def Invocation.fill (i : Invocation) (b : List (String × String)) : Invocation :=
  { i with named := i.named.map fun (k, v) => (k, subst v b), positional := i.positional.map (subst · b) }

def Item.fill (b : List (String × String)) : Item → Item
  | .rule r => .rule (r.fill b)
  | .use i loc => .use (i.fill b) loc

/-- The set with `b` filled in everywhere. With `guard`, its guard too. -/
def RuleSet.fill (rs : RuleSet) (b : List (String × String)) (guard : Bool := true) : RuleSet :=
  { rs with
    items := rs.items.map (Item.fill b)
    domain := subst rs.domain b
    trump := subst rs.trump b
    guard := if guard then subst rs.guard b else rs.guard }

/-- Every `{name}` a `const` names, filled in. Done once the whole system is
read, so a `replace const` changes every rule that uses it. -/
def Program.fillConsts (p : Program) : Program :=
  let values := p.consts.map fun (name, v, _) => (name, toString v)
  { p with
    blocks := p.blocks.map fun (n, rs) => (n, rs.fill values)
    situations := p.situations.map (·.fill values)
    root := p.root.map (·.fill values)
    defs := p.defs.map fun (n, body, loc) => (n, subst body values, loc) }

/-- How deep directories, imports and `extends` may nest: deeper is taken to
be a loop (a link to a directory above, say). -/
def maxNesting : Nat := 64

/-- The `.bid` files under `dir`, in path order, at most `depth` directories
down. -/
def bidFiles (dir : System.FilePath) (depth : Nat := maxNesting) : IO (List System.FilePath) := do
  let entries ← dir.readDir
  let sorted := entries.toList.map (·.path) |>.toArray.qsort (·.toString < ·.toString) |>.toList
  let mut out := []
  for path in sorted do
    if ← path.isDir then
      match depth with
      | 0 => throw (IO.userError s!"directories nest more than {maxNesting} deep under {path}")
      | d + 1 => out := out ++ (← bidFiles path d)
    else if path.extension == some "bid" then out := out ++ [path]
  return out

def relative (path root : System.FilePath) : String :=
  let p := path.toString
  let r := root.toString ++ "/"
  if p.startsWith r then String.ofList (p.toList.drop r.length) else p

def readForest (path root : System.FilePath) : IO (List Node) := do
  return readNodes (← IO.FS.readFile path) (relative path root)

def liftParse {α : Type} : Parse α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError (toString e))

/-- The nearest `conventions/` directory above a system's, at most `depth`
directories up. -/
def conventionsDir (dir : System.FilePath) (depth : Nat := maxNesting) : IO (Option System.FilePath) := do
  match dir.parent, depth with
  | none, _ | _, 0 => return none
  | some parent, d + 1 =>
    let c := parent / "conventions"
    if ← c.isDir then return some c
    else if parent == dir then return none
    else conventionsDir parent d

/-- A problem with what a system's files say, as an error to stop on. -/
def failAt {α : Type} (loc : Option Loc) (message : String) (hint : String := "") : IO α :=
  throw (IO.userError (toString ({ loc, message, hint } : SourceError)))

/-- The names of the directories in `dir` that hold `.bid` files, sorted. -/
def systemsIn (dir : System.FilePath) : IO (List String) := do
  let mut out := []
  for e in ← dir.readDir do
    if ← e.path.isDir then
      if (← e.path.readDir).any (·.path.extension == some "bid") then out := out ++ [e.fileName]
  return (out.toArray.qsort (· < ·)).toList

/-- `chain`, from where `name` first is, then `name` again: `a -> b -> a`. -/
def cycleText (chain : List String) (name : String) : String :=
  " -> ".intercalate (chain.dropWhile (· != name) ++ [name])

/-- Every module the forests import, directly or through another, each read
once, depth first, less those in `already`, which the system it extends read:
`import stayman` reads `conventions/stayman.bid`. Each module's name, path and
contents. Imports nest at most `maxNesting` deep. -/
def readImports (forests : List (List Node)) (root : Option System.FilePath) (already : List String) :
    IO (List (String × System.FilePath × List Node)) := do
  let found ← IO.mkRef ([] : List (String × System.FilePath × List Node))
  let rec visit (forest : List Node) (chain : List String) : IO Unit :=
    if _h : chain.length ≥ maxNesting then
      failAt none s!"imports nest more than {maxNesting} deep: {" -> ".intercalate chain}"
    else do
    for n in forest do
      if n.head != "import" then continue
      for name in (splitAt ',' n.rest).map trim do
        if name.isEmpty then failAt n.loc "`import` needs a module name" "e.g. import stayman"
        if chain.contains name then failAt n.loc s!"import cycle: {cycleText chain name}"
        if (← found.get).any (·.1 == name) || already.contains name then continue
        let path := root.map (· / s!"{name}.bid")
        let exists_ ← match path with
          | some p => p.isDir.map (!·) >>= fun notDir => do return notDir && (← p.pathExists)
          | none => pure false
        let some path := path.filter (fun _ => exists_) | do
          let have_ ← match root with
            | some r => do
              let names := (← r.readDir).toList.filter (·.path.extension == some "bid") |>.map
                fun e => (e.path.fileStem.getD e.fileName)
              pure (names.toArray.qsort (· < ·)).toList
            | none => pure []
          failAt n.loc s!"no module named {quoted name}"
            s!"modules are conventions/<name>.bid; have: {if have_.isEmpty then "none" else ", ".intercalate have_}"
        let module ← readForest path ((root.getD ".").parent.getD ".")
        if let some decl := module.find? (·.head == "system") then
          failAt decl.loc "a module cannot declare a system" "the importing system's own files carry `system`"
        found.modify (· ++ [(name, path, module)])
        visit module (chain ++ [name])
  termination_by maxNesting - chain.length
  decreasing_by simp only [List.length_append, List.length_singleton]; omega
  for forest in forests do visit forest []
  found.get

/-- One system on top of the one it extends, or on `bottom` (the prelude): its
program, the modules read, and every file read. Locations are relative to
`nameRoot`; `chain` is the systems extending this one, outermost first.
Systems extend at most `maxNesting` deep. -/
def readLayer (dir nameRoot : System.FilePath) (chain : List String) (bottom : Program) :
    IO (Program × List String × List System.FilePath) :=
  if _h : chain.length ≥ maxNesting then
    failAt none s!"systems extend more than {maxNesting} deep: {" -> ".intercalate chain}"
  else do
  let files ← bidFiles dir
  if files.isEmpty then failAt none s!"no .bid files under {dir}"
  let forests ← files.mapM (readForest · nameRoot)
  let id := (dir.fileName).getD dir.toString
  let chain := chain ++ [id]
  let extends_ := forests.flatten.filter (·.head == "system") |>.flatMap (·.children)
    |>.filter (·.head == "extends")
  let (base, modules, read) ← match extends_ with
    | [] => pure (bottom, ([] : List String), ([] : List System.FilePath))
    | e :: more => do
      if let some again := more.head? then
        failAt again.loc s!"the system already extends {quoted e.rest}"
      let parent := e.rest
      if parent.isEmpty || parent.contains ' ' then
        failAt e.loc "`extends` takes one system id" "e.g. extends sayc-booklet"
      if chain.contains parent then failAt e.loc s!"extends cycle: {cycleText chain parent}"
      let siblings := dir.parent.getD "."
      let have_ ← systemsIn siblings
      if !have_.contains parent then
        failAt e.loc s!"no system named {quoted parent}"
          s!"systems are directories beside this one; have: {if have_.isEmpty then "none" else ", ".intercalate have_}"
      readLayer (siblings / parent) siblings chain bottom
  let found ← readImports forests (← conventionsDir dir) modules
  let p ← liftParse (parseProgram (forests ++ found.map (·.2.2)) base)
  if p.systemId != id then
    failAt none s!"{dir}/ declares `system {p.systemId}` but sits in a directory named {quoted id}"
  return (p, modules ++ found.map (·.1), read ++ files ++ found.map (·.2.1))
termination_by maxNesting - chain.length
decreasing_by simp only [List.length_append, List.length_singleton]; omega

/-- The standard library: the conditions and call classes every system reads
first, from the compiler's `prelude/` (`Bid.Surface.preludeDir`). -/
def loadPrelude (dir : System.FilePath) : IO Program := do
  if !(← dir.isDir) then throw (IO.userError s!"no prelude at {dir}")
  let files ← bidFiles dir
  let forests ← files.mapM (readForest · (dir.parent.getD "."))
  liftParse (parseProgram forests)

/-- A system's program, read from `systems/<id>/` on top of the prelude in
`prelude`, and every file of the system read. -/
def readSystem (dir prelude : System.FilePath) : IO (Program × List System.FilePath) := do
  let (p, _, files) ← readLayer dir dir [] (← loadPrelude prelude)
  return (p.fillConsts, files)

/-- The compiler's own folder, `bid/`: the binary sits in `.lake/build/bin/`
under it. -/
def compilerRoot : IO System.FilePath := do
  let app ← IO.appPath
  let some root := app.parent >>= (·.parent) >>= (·.parent) >>= (·.parent)
    | throw (IO.userError s!"no compiler folder above {app}")
  return root

/-- The prelude every system reads: `prelude/` in the compiler's folder. -/
def preludeDir : IO System.FilePath := return (← compilerRoot) / "prelude"

/-- A system's program, read from `systems/<id>/`, on top of the prelude. -/
def loadSystem (dir : System.FilePath) : IO Program :=
  return (← readSystem dir (← preludeDir)).1

end Bid.Surface
