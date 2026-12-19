import Lean
import Bid.Surface.Load

/-!
# bidc's documentation data: every declaration of the compiler, what each theorem is about, and what each result rests on

In: the compiled compiler (`lake build`): the `Bid` library and `Main`. Out:
`docs/bidc/data.js` under the repo root, which the documentation page
(`docs/bidc/index.html`) draws: the data as JSON, set as `window.bidcDocs`, so
the page also works opened as a file.

```
lake exe proofmap ../docs/bidc/data.js           # write it
lake exe proofmap ../docs/bidc/data.js --check   # exit 1 when it is not what would be written
```

For each module: its path, its length, its doc's first paragraph, its source,
and where its text names a declaration (`references`). For each
declaration with a place in the source: its name, module, line, kind, doc and
statement. A theorem also gives the declarations its statement is about and
the `native_decide` facts its proof rests on (each `native_decide` adds an
axiom of its own, `nativeRoot?`). A *result* is a documented theorem nothing else
uses; each declaration lists the results whose proofs use it, directly
or not. A compiler-made helper (a `match_1`, a `_proof_2`, a private name)
counts as the declaration it belongs to. Also the prelude's conditions and
call classes, as `Bid.Surface.loadPrelude` reads them.
-/

open Lean Meta

namespace ProofMap

/-- The theorem whose `native_decide` added axiom `a`, if one did: Lean
names the axiom `<theorem>._native.native_decide.ax_…`. -/
def nativeRoot? (a : Name) : Option Name :=
  let cs := a.components
  (cs.idxOf? `_native).map fun i => (cs.take i).foldl (fun n c => n ++ c) .anonymous

/-- A name as the source writes it. -/
def shown (n : Name) : Name := (privateToUserName? n).getD n

structure Decl where
  name : Name
  module : Nat
  line : Nat
  endLine : Nat
  kind : String
  doc : Option String
  statement : Option String
  info : ConstantInfo
  deriving Inhabited

/-- The module doc's first paragraph after its heading. -/
def moduleSummary (doc : String) : String :=
  let paras := (doc.trimAscii.toString.splitOn "\n\n").filter (fun p => !p.trimAscii.toString.startsWith "#")
  (paras.head?.getD "").trimAscii.toString

def kindOf (env : Environment) (n : Name) : ConstantInfo → Option String
  | .thmInfo _ => some "theorem"
  | .defnInfo _ => some (if isInstanceCore env n then "instance" else if env.isProjectionFn n then "field" else "def")
  | .opaqueInfo _ => some "def"
  | .inductInfo _ => some (if isStructure env n then "structure" else "inductive")
  | .axiomInfo _ => some "axiom"
  | _ => none

def str (s : String) : Json := .str s

/-- A name as the `.ilean` files write it. -/
def nameOf (s : String) : Name := s.toName

/-- Where a module's text names a declaration, from Lean's `.ilean` record of
the module: each name on one line, as its line (from 1), its first column, the
column after it, and the declaration, flattened, in order. -/
def references (ilean : System.FilePath) (resolve : String → Option Nat) : IO (Array Nat) := do
  let some json := (Json.parse (← IO.FS.readFile ilean)).toOption | return #[]
  let some refs := (json.getObjVal? "references").toOption | return #[]
  let .obj kvs := refs | return #[]
  let mut out : Array (Nat × Nat × Nat × Nat) := #[]
  for (key, info) in kvs.toArray do
    let some ident := (Json.parse key).toOption | continue
    let some n := ((ident.getObjVal? "c").bind (·.getObjValAs? String "n")).toOption | continue
    let some target := resolve n | continue
    let mut ranges : Array Json := #[]
    if let .ok d := info.getObjVal? "definition" then ranges := ranges.push d
    if let .ok (.arr us) := info.getObjVal? "usages" then ranges := ranges ++ us
    for r in ranges do
      let .arr xs := r | continue
      let nums := xs.filterMap fun x => (x.getNat?).toOption
      if nums.size ≥ 4 && nums[0]! == nums[2]! then
        out := out.push (nums[0]! + 1, nums[1]!, nums[3]!, target)
  let sortedRefs := out.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 < b.2.1)
  return (sortedRefs.toList.eraseDups.toArray).flatMap fun (l, c, e, t) => #[l, c, e, t]


/-- The data, as JSON. -/
def collect (env : Environment) : MetaM Json := do
  let moduleNames := env.header.moduleNames
  let inBid (n : Name) : Option Nat := do
    let idx ← env.getModuleIdxFor? n
    let m := moduleNames[idx.toNat]!
    if (`Bid).isPrefixOf m || m == `Main then some idx.toNat else none
  -- The declarations with a place in the source.
  let mut found : Array (Name × Nat × ConstantInfo) := #[]
  for (n, info) in env.constants.toList do
    let some mi := inBid n | continue
    if (shown n).isInternalDetail || isAuxRecursor env n || isNoConfusion env n then continue
    if (kindOf env n info).isNone then continue
    found := found.push (n, mi, info)
  let mut decls : Array Decl := #[]
  for (n, mi, info) in found do
    let some ranges ← findDeclarationRanges? n | continue
    let kind := (kindOf env n info).get!
    let statement ← match kind with
      | "theorem" | "def" | "field" | "axiom" => pure (some (toString (← ppExpr info.type)))
      | _ => pure none
    decls := decls.push { name := shown n, module := mi, line := ranges.range.pos.line,
                          endLine := ranges.range.endPos.line, kind,
                          doc := ← findDocString? env n, statement, info }
  decls := decls.qsort fun a b => a.module < b.module || (a.module == b.module && (a.line < b.line ||
    (a.line == b.line && a.name.toString < b.name.toString)))
  let index : Std.HashMap Name Nat := decls.zipIdx.foldl (fun m (d, i) => m.insert d.name i) {}
  -- A constant's declaration: itself, or the nearest enclosing one.
  let rep (n : Name) : Option Nat := Id.run do
    let mut s := shown n
    while !s.isAnonymous do
      if let some i := index[s]? then return some i
      s := s.getPrefix
    return none
  -- What each declaration uses, its helpers' uses included.
  let mut uses : Array (Std.HashSet Nat) := decls.map fun _ => {}
  for (n, info) in env.constants.toList do
    if (inBid n).isNone then continue
    let some i := rep n | continue
    let used := info.type.getUsedConstants ++ ((info.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
    for c in used do
      if let some j := rep c then
        if j != i then uses := uses.modify i (·.insert j)
  let isThm (i : Nat) := decls[i]!.kind == "theorem"
  -- Results: documented theorems nothing else uses.
  let mut usedBySome : Std.HashSet Nat := {}
  for i in [0:decls.size] do
    for j in uses[i]! do usedBySome := usedBySome.insert j
  let results := (List.range decls.size).filter fun i =>
    isThm i && decls[i]!.doc.isSome && !usedBySome.contains i
  -- Each declaration's results.
  let mut resultsOf : Array (Array Nat) := decls.map fun _ => #[]
  for (r, k) in results.zipIdx do
    let mut seen : Std.HashSet Nat := {}
    let mut stack := #[r]
    while h : stack.size > 0 do
      let i := stack[stack.size - 1]
      stack := stack.pop
      if seen.contains i then continue
      seen := seen.insert i
      resultsOf := resultsOf.modify i (·.push k)
      for j in uses[i]! do stack := stack.push j
  let sorted (xs : Array Nat) : Array Json := (xs.qsort (fun a b => a < b)).map fun (i : Nat) => toJson i
  -- The compiler's modules, numbered from 0 in the order Lean loaded them.
  let used := (decls.map (·.module)).toList.eraseDups.mergeSort (· ≤ ·)
  let moduleOf : Std.HashMap Nat Nat := used.zipIdx.foldl (fun m (mi, k) => m.insert mi k) {}
  let mut declsJson : Array Json := #[]
  for (d, i) in decls.zipIdx do
    let mut fields : List (String × Json) :=
      [("n", str d.name.toString), ("m", toJson moduleOf[d.module]!), ("l", toJson d.line),
       ("e", toJson d.endLine), ("k", str d.kind)]
    if let some doc := d.doc then fields := fields ++ [("d", str doc.trimAscii.toString)]
    if let some s := d.statement then fields := fields ++ [("s", str s)]
    if d.kind == "theorem" then
      let about := (d.info.type.getUsedConstants.filterMap rep).filter (fun j => !isThm j && j != i)
      let about := about.foldl (fun (acc : Array Nat) j => if acc.contains j then acc else acc.push j) #[]
      unless about.isEmpty do fields := fields ++ [("a", .arr (sorted about))]
      let axioms ← collectAxioms d.info.name
      let natives := (axioms.toList.filterMap nativeRoot?).filterMap (index[·]?)
      unless natives.isEmpty do fields := fields ++ [("x", .arr (sorted natives.toArray))]
    unless resultsOf[i]!.isEmpty do fields := fields ++ [("r", .arr (sorted resultsOf[i]!))]
    unless uses[i]!.isEmpty do fields := fields ++ [("u", .arr (sorted uses[i]!.toArray))]
    declsJson := declsJson.push (Json.mkObj fields)
  -- Each module: its source, and where its text names a declaration.
  let mut modulesJson : Array Json := #[]
  for mi in used do
    let m := moduleNames[mi]!
    let path := "/".intercalate (m.components.map toString) ++ ".lean"
    let src ← IO.FS.readFile path
    let summary := ((getModuleDoc? env m).bind (·[0]?)).map (moduleSummary ·.doc) |>.getD ""
    let refs ← references ((System.FilePath.mk ".lake/build/lib/lean" / path).withExtension "ilean") fun s => rep (nameOf s)
    modulesJson := modulesJson.push (Json.mkObj
      [("name", str m.toString), ("path", str path), ("lines", toJson (src.splitOn "\n").length),
       ("doc", str summary), ("src", str src), ("refs", .arr (refs.map toJson))])
  -- The prelude, as the compiler reads it: each condition and call class, and where it is.
  let prelude ← Bid.Surface.loadPrelude "prelude"
  let at_ (loc : Bid.Surface.Loc) : List (String × Json) := [("f", str loc.file), ("l", toJson loc.line)]
  let conditions := prelude.conditions.map fun c =>
    Json.mkObj ([("h", str (" ".intercalate c.header)), ("b", str c.body)] ++ at_ c.loc)
  let classes := prelude.classes.map fun c => Json.mkObj ([("h", str c.name), ("b", str c.body)] ++ at_ c.loc)
  return Json.mkObj [("modules", .arr modulesJson), ("decls", .arr declsJson),
                     ("results", .arr (results.toArray.map fun (i : Nat) => toJson i)),
                     ("conditions", .arr conditions.toArray), ("classes", .arr classes.toArray)]

end ProofMap

open ProofMap in
unsafe def main (args : List String) : IO UInt32 := do
  let (path, check) ← match args with
    | [p] => pure (p, false)
    | [p, "--check"] => pure (p, true)
    | _ => do IO.eprintln "usage: proofmap <data.js> [--check]"; return 2
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `Bid }, { module := `Main }] {} (loadExts := true)
  let ctx : Core.Context := { fileName := "<proofmap>", fileMap := default, maxHeartbeats := 0,
                              openDecls := [.simple `Bid []],
                              options := ({} : Options).set `format.width (100 : Nat) }
  let (json, _) ← (collect env).run' {} |>.toIO ctx { env }
  let text := "window.bidcDocs = " ++ json.compress ++ ";\n"
  if check then
    let current ← if ← System.FilePath.pathExists path then IO.FS.readFile path else pure ""
    if current == text then return 0
    IO.eprintln s!"{path} is out of date: run `just bid proofs`"
    return 1
  if let some dir := (System.FilePath.mk path).parent then IO.FS.createDirAll dir
  IO.FS.writeFile path text
  IO.println s!"wrote {path}  {text.utf8ByteSize / 1024} KB"
  return 0
