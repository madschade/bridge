import Bid.Cli.Args
import Bid.Cli.Common

/-!
# `bidc check`, `bidc build` and `bidc emit`

In: the global options and the command's own. Out: what was written printed,
and the exit code: 0, 1 when a system has errors, 2 (as a thrown `error:`)
when what was asked for is wrong.

`check` compiles every system and reports. `build` writes every system's tree
of auctions and decision table into `<out>/<id>/`. `emit` compiles systems to
Python and TypeScript modules.
-/

namespace Bid.Cli

open Bid Bid.Surface Bid.Build

def buildSpec : Spec :=
  { flags := ["--no-flat", "--no-db", "--force"],
    values := ["--out", "--cap"] }

/-- `path` under the compiler's folder, as a path from there; or as it is. -/
def fromRoot (path : System.FilePath) : IO String := do
  let path ← if path.isAbsolute then pure path else do pure ((← IO.currentDir) / path)
  return relative path.normalize (← compilerRoot)

def cmdBuild (g : Global) (a : Given) : IO UInt32 := do
  let out : System.FilePath := (a.get? "--out").map System.FilePath.mk |>.getD ((← compilerRoot) / "out")
  let cap ← IO.ofExcept (a.nat? "--cap")
  let systems ← discoverSystems g.src
  let many := systems.length > 1
  let mut code : UInt32 := 0
  for src in systems do
    label src many g.colour
    let c ← compile src
    let failed ← report c.graph g.colour
    code := code ||| failed
    if failed != 0 && !a.has "--force" then
      IO.println "\nnot writing artifacts (compile errors). --force to write anyway."
      continue
    let dir := out / c.program.systemId
    let s ← writeAll dir c.header c.graph (rows := !a.has "--no-flat") (db := !a.has "--no-db") (cap := cap)
    let rel ← fromRoot dir
    IO.println s!"\nwrote {rel}/graph.json        {fmtBytes s.bytesGraph}"
    let table := c.system.table.render
    IO.FS.writeFile (dir / "table.json") table
    IO.println s!"wrote {rel}/table.json        {fmtBytes table.utf8ByteSize}"
    if !a.has "--no-flat" then
      let note := match s.cappedAt with | some n => s!" (capped at {n})" | none => ""
      IO.println s!"wrote {rel}/bids.json         {fmtBytes s.bytesRows}  {s.rows} rows{note}"
      if !a.has "--no-db" then
        IO.println s!"wrote {rel}/bids.db           {fmtBytes s.bytesDb}  {s.dbRows} rows"
    if many then IO.println ""
  return code

/-- A system's header and decision table (`System.table`). -/
def tableOf (dir : System.FilePath) : IO (Header × Json) := do
  let (program, _) ← readSystem dir (← preludeDir)
  let (sys, _) ← liftParse (translate program)
  return ({ id := program.systemId, name := program.name, summary := program.summary }, sys.table)

def emitSpec : Spec := { values := ["--system", "--python-out", "--ts-out"] }

/-- Where the TypeScript `System`, `bidder.ts`, and the `runtime.ts` it
imports are, under the compiler's folder. -/
def tsRuntimeDir : System.FilePath := "reader" / "src" / "bidreader" / "ts"

/-- Write `text` to `dir / file`, and say so. -/
def writeOut (dir : System.FilePath) (file : String) (text : String) : IO Unit := do
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / file) text
  IO.println s!"wrote {dir / file}  {fmtBytes text.utf8ByteSize}"

/-- `bidc emit`: each system named by `--system`, or every system, compiled to
a Python module in `--python-out` and a TypeScript module in `--ts-out`
(`Lower.python`, `Lower.typescript`), with an index of them in each, without
walking the systems' positions or checking them. The TypeScript folder also
gets `bidder.ts` and `runtime.ts`, which the modules import. -/
def cmdEmit (g : Global) (a : Given) : IO UInt32 := do
  let py := a.get? "--python-out"
  let ts := a.get? "--ts-out"
  if py.isNone && ts.isNone then
    IO.eprintln "bidc emit: error: one of --python-out <dir> and --ts-out <dir> is required"
    return 2
  let named := a.getAll "--system"
  let dirs ← if named.isEmpty then discoverSystems g.src else named.mapM (oneSystem g <| some ·)
  let mut systems : Array Lower.Emitted := #[]
  for dir in dirs do
    let (h, table) ← tableOf dir
    systems := systems.push
      { id := h.id, title := if h.name.isEmpty then h.id else h.name, summary := h.summary, table }
  if let some out := py then
    for e in systems do
      writeOut out s!"{Lower.pythonModule e.id}.py" (Lower.python e)
      writeOut out (Lower.pythonTable e.id) e.table.render
    writeOut out "index.py" (Lower.pythonIndex systems.toList)
  if let some out := ts then
    for e in systems do writeOut out s!"{e.id}.ts" (Lower.typescript e)
    writeOut out "index.ts" (Lower.typescriptIndex systems.toList)
    let runtime := (← compilerRoot) / tsRuntimeDir
    for file in ["bidder.ts", "runtime.ts"] do
      writeOut out file (← IO.FS.readFile (runtime / file))
  return 0

def checkSpec : Spec := { flags := ["--strict"] }

/-- `bidc check`: compile every system and report; with `--strict`, warnings
fail it too. -/
def cmdCheck (g : Global) (a : Given) : IO UInt32 := do
  let systems ← discoverSystems g.src
  let many := systems.length > 1
  let mut code : UInt32 := 0
  for src in systems do
    label src many g.colour
    let c ← compile src
    code := code ||| (← report c.graph g.colour)
    if a.has "--strict" && !c.graph.warnings.isEmpty then
      IO.println "strict: warnings are errors"
      code := code ||| 1
    if many then IO.println ""
  return code

end Bid.Cli
