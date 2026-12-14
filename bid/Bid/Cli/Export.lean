import Bid.Cli.Args
import Bid.Cli.Common

/-!
# `bidc build`, `bidc export` and `bidc check`

In: the global options and the command's own. Out: each system's artifacts
written, what was written printed, and the exit code: 0, 1 when a system was
not written, 2 (as a thrown `error:`) when what was asked for is wrong.

`check` compiles every system and reports. `build` writes every system into
`<out>/<id>/`. `export` writes one system, or
with `--all` every system, into a directory a consumer owns, and does not
rewrite an export that is current: one whose fingerprint (`fingerprintFile`)
matches, its files in place.
-/

namespace Bid.Cli

open Bid Bid.Surface Bid.Build

/-- What `export --all` writes beside the systems' directories: their ids,
names and summaries. -/
def systemsIndex : String := "systems.json"

/-- What `export --web` writes. -/
def webFiles : List String := ["index.json", "meanings.json", "nodes"]

/-- What `export` writes; the files it warns before overwriting. -/
def exportedFiles : List String := ["bids.json", "bids.db", "graph.json", systemsIndex] ++ webFiles

/-- Beside an export: the fingerprint of everything it was built from. -/
def fingerprintFile : String := ".bidc-fingerprint"

/-- The options that shape an export's files. -/
structure Shape where
  db : Bool := true
  cap : Option Nat := none
  web : Bool := false
  shardSize : Nat := shardSize

/-- What an export hashes: the compiler (its binary and the prelude), every
source file the system reads, named from the folder above `systems/`, and the
options that shape the output. A changed compiler is never taken for a current
export. -/
def fingerprint (src : System.FilePath) (files : List System.FilePath) (shape : Shape) : IO String := do
  let mut bytes ← IO.FS.readBinFile (← IO.appPath)
  let prelude ← preludeDir
  for f in ← bidFiles prelude do
    bytes := bytes ++ s!"prelude {relative f prelude}\n".toUTF8 ++ (← IO.FS.readBinFile f)
  let root := (src.parent >>= (·.parent)).getD "."
  let files := files.toArray.qsort (·.toString < ·.toString) |>.toList.eraseDups
  for f in files do
    bytes := bytes ++ s!"source {relative f root}\n".toUTF8 ++ (← IO.FS.readBinFile f)
  let cap := match shape.cap with | some n => toString n | none => "null"
  bytes := bytes ++ s!"\{\"cap\": {cap}, \"db\": {shape.db}, \"web\": {shape.web}, \"shard\": {shape.shardSize}}".toUTF8
  return Sha256.hex bytes

/-- The size line and the files written, as `export` prints them. -/
def printWritten (id : String) (dest : System.FilePath) (shape : Shape) (s : WriteStats) : IO Unit := do
  IO.println s!"\nexported {id} to {dest}"
  IO.println s!"  bids.json   {fmtBytes s.bytesRows}  {s.rows} rows"
  if shape.db then IO.println s!"  bids.db     {fmtBytes s.bytesDb}  {s.dbRows} rows"
  IO.println s!"  graph.json  {fmtBytes s.bytesGraph}"

/-- One system compiled and written to `dest`: the exit code, and its header
when it was written or what is there is current. The fingerprint is removed
before writing and written after a clean export, so an interrupted or forced
one is never taken for current. -/
def exportOne (g : Global) (src dest : System.FilePath) (shape : Shape) (force rebuild : Bool) :
    IO (UInt32 × Option Header) := do
  let (program, files) ← readSystem src (← preludeDir)
  let print ← fingerprint src files shape
  let marker := dest / fingerprintFile
  let wanted := if shape.web then webFiles
    else ["bids.json", "graph.json"] ++ (if shape.db then ["bids.db"] else [])
  let header : Header := { id := program.systemId, name := program.name, summary := program.summary }
  if !rebuild && (← marker.pathExists) then
    let current := (← IO.FS.readFile marker).trimAscii.toString == print
    if current && (← wanted.allM fun (f : String) => (dest / f).pathExists) then
      IO.println s!"{program.systemId}: up to date in {dest} (sources and compiler unchanged); --rebuild to export anyway"
      return (0, some header)
  let c ← compile src
  let code ← report c.graph g.colour
  if code != 0 && !force then
    IO.println s!"\nnot exporting {systemName src} (compile errors). --force to export anyway."
    return (code, none)
  if ← marker.pathExists then IO.FS.removeFile marker
  if shape.web then
    let s ← writeWeb dest c.graph s!"bidc:{print}" shape.shardSize shape.cap
    if code == 0 then IO.FS.writeFile marker (print ++ "\n")
    IO.println s!"\nexported {header.id} to {dest} (web)"
    IO.println s!"  meanings.json  {fmtBytes s.bytesMeanings}  {s.meanings} meanings"
    IO.println s!"  nodes/         {fmtBytes s.bytesNodes}  {s.shards} files, {s.nodes} nodes"
    IO.println s!"  version        {s.version}"
    return (code, some header)
  let s ← writeAll dest header c.graph (db := shape.db) (cap := shape.cap)
  if code == 0 then IO.FS.writeFile marker (print ++ "\n")
  printWritten header.id dest shape s
  return (code, some header)

/-- Whether `dest` holds no exported file, or the user agreed to replace them. -/
def mayOverwrite (dest : System.FilePath) (agreed : Bool) : IO Bool := do
  if !(← dest.isDir) then return true
  let names := (← dest.readDir).toList.map (·.fileName) |>.filter exportedFiles.contains
  let existing := names.toArray.qsort (· < ·) |>.toList
  if existing.isEmpty || agreed then return true
  IO.println s!"{dest} already holds: {", ".intercalate existing}"
  IO.println "pass --yes to overwrite (the files are derived; keep the source in git)"
  return false

/-- `dest`, created with `--create` (an error without), as a full path with
links followed. -/
def exportRoot (dest : System.FilePath) (create : Bool) : IO System.FilePath := do
  if !(← dest.pathExists) then
    if !create then
      let full ← if dest.isAbsolute then pure dest else do pure ((← IO.currentDir) / dest)
      sourceError s!"{full.normalize} does not exist" "create it, or pass --create"
    IO.FS.createDirAll dest
  IO.FS.realPath dest

def exportSpec : Spec :=
  { flags := ["--all", "--no-db", "--web", "--create", "--yes", "--force", "--rebuild"]
    values := ["--to", "--system", "--shard-size", "--cap"]
    required := ["--to"]
    short := [("-y", "--yes")] }

def cmdExport (g : Global) (a : Given) : IO UInt32 := do
  let to := (a.get? "--to").getD "."
  let shape : Shape := { db := !a.has "--no-db", cap := ← IO.ofExcept (a.nat? "--cap"), web := a.has "--web",
                         shardSize := ((← IO.ofExcept (a.nat? "--shard-size")).filter (· > 0)).getD shardSize }
  let force := a.has "--force"
  let agreed := force || a.has "--yes"
  let root ← exportRoot to (a.has "--create")
  let named := a.getAll "--system"
  if !a.has "--all" && named.length ≤ 1 then
    let src ← oneSystem g named.head?
    if !(← mayOverwrite root agreed) then return 1
    return (← exportOne g src root shape force (a.has "--rebuild")).1
  if a.has "--all" && !named.isEmpty then sourceError "--all and --system are exclusive" "pass one of them"
  -- Every system, or the ones named, each in a folder of its own, with an index.
  let systems ← if named.isEmpty then discoverSystems g.src else named.mapM (oneSystem g <| some ·)
  for d in root :: systems.map (root / systemName ·) do
    if !(← mayOverwrite d agreed) then return 1
  let mut worst : UInt32 := 0
  let mut index : Array Header := #[]
  for src in systems do
    label src true g.colour
    let (code, header) ← exportOne g src (root / systemName src) shape force (a.has "--rebuild")
    worst := max worst code
    if let some h := header then index := index.push h
  if index.size < systems.length then
    IO.println s!"\nnot writing {root / systemsIndex}: not every system exported"
    return if worst == 0 then 1 else worst
  IO.FS.writeFile (root / systemsIndex) ((Json.arr (index.toList.map (·.json))).pretty ++ "\n")
  IO.println s!"\nwrote {root / systemsIndex}  {index.size} systems"
  return worst

def buildSpec : Spec :=
  { flags := ["--no-flat", "--no-db", "--force"], values := ["--out", "--cap"] }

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
    if !a.has "--no-flat" then
      let note := match s.cappedAt with | some n => s!" (capped at {n})" | none => ""
      IO.println s!"wrote {rel}/bids.json         {fmtBytes s.bytesRows}  {s.rows} rows{note}"
      if !a.has "--no-db" then
        IO.println s!"wrote {rel}/bids.db           {fmtBytes s.bytesDb}  {s.dbRows} rows"
    if many then IO.println ""
  return code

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
