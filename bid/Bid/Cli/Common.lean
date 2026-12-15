import Bid.Surface
import Bid.Build
import Bid.Lower

/-!
# What the commands share

In: the global options and a source folder. Out: the systems in it, one system
compiled, the report on a compile, and the forms errors and sizes are printed
in.
-/

namespace Bid.Cli

open Bid Bid.Surface Bid.Build

/-- The options before the command. -/
structure Global where
  src : System.FilePath
  colour : Bool := true
  /-- Accepted for `bidc`'s command line; the work is spread over every core
  whatever it says. -/
  jobs : Option Nat := none

/-- Terminal colours, or none: red, yellow, dim, bold, off. -/
structure Palette where
  red : String
  yellow : String
  dim : String
  bold : String
  off : String

def palette (enabled : Bool) : Palette :=
  if enabled then ⟨"\x1b[31m", "\x1b[33m", "\x1b[2m", "\x1b[1m", "\x1b[0m"⟩ else ⟨"", "", "", "", ""⟩

/-- A problem with what was asked for, as `bidc` prints it: `error: <message>`,
and a hint on the next line. The command exits 2. -/
def sourceError {α : Type} (message : String) (hint : String := "") : IO α :=
  failAt none message hint

/-- Does `dir` hold a `.bid` file directly? -/
def holdsBid (dir : System.FilePath) : IO Bool := do
  return (← dir.readDir).any (·.path.extension == some "bid")

/-- Every `<src>/<id>/` holding a `.bid` file, in name order; or `src` itself,
when it holds `.bid` files, so `--src` can point straight at one system. -/
def discoverSystems (src : System.FilePath) : IO (List System.FilePath) := do
  if !(← src.pathExists) then sourceError s!"no source directory at {src}"
  if ← holdsBid src then return [src]
  let dirs := (← src.readDir).toList.map (·.path) |>.toArray.qsort (·.toString < ·.toString) |>.toList
  let found ← dirs.filterM fun d => do if ← d.isDir then holdsBid d else pure false
  if found.isEmpty then sourceError s!"no .bid files under {src}" "expected systems/<id>/*.bid"
  return found

def systemName (dir : System.FilePath) : String := dir.fileName.getD dir.toString

/-- The one system a command acts on: the one `--system` names, or the only one. -/
def oneSystem (g : Global) (system : Option String) : IO System.FilePath := do
  let systems ← discoverSystems g.src
  let names := ", ".intercalate (systems.map systemName)
  match system with
  | some id =>
    match systems.find? (systemName · == id) with
    | some s => return s
    | none => sourceError s!"no system named '{id}'" s!"have: {names}"
  | none =>
    if systems.length > 1 then sourceError "several systems available" s!"pass --system <id>; have: {names}"
    return systems.head!

/-- A system compiled: its program, every source file read, the system it
translates to, and its graph. -/
structure Compiled where
  program : Program
  files : List System.FilePath
  system : Bid.System
  graph : Graph

/-- A problem translation found, as a diagnostic. -/
def _root_.Bid.Surface.SourceError.diagnostic (e : SourceError) : Diagnostic :=
  { level := .error, message := e.message, loc := (e.loc.map toString).getD "", hint := e.hint }

/-- `dir` compiled: what translation found wrong reported first, then what
the checks find. -/
def compile (dir : System.FilePath) : IO Compiled := do
  let (p, files) ← readSystem dir (← preludeDir)
  let (sys, errors) ← liftParse (translate p)
  let g ← Bid.Build.build sys
  let found := errors.toArray.map (·.diagnostic) ++ g.diagnostics
  let diagnostics := found.foldl (init := (#[], ({} : Std.HashSet (String × String × String))))
    (fun (out, seen) d =>
      let k := (d.level.name, d.message, d.loc)
      if seen.contains k then (out, seen) else (out.push d, seen.insert k)) |>.1
  return { program := p, files, system := sys, graph := { g with diagnostics } }

def Compiled.header (c : Compiled) : Header :=
  { id := c.program.systemId, name := c.program.name, summary := c.program.summary }

/-- The report on a compile: what the checks found, at most `limit` errors
and `limit` warnings, then its size and whether it passed. The exit code: 1
when it has errors. -/
def report (g : Graph) (colour : Bool) (limit : Nat := 25) : IO UInt32 := do
  let c := palette colour
  let errors := g.errors
  let warnings := g.warnings
  for d in errors.toList.take limit do IO.println s!"{c.red}{d.render}{c.off}\n"
  if errors.size > limit then IO.println s!"{c.dim}… and {errors.size - limit} more errors{c.off}\n"
  for d in warnings.toList.take limit do IO.println s!"{c.yellow}{d.render}{c.off}\n"
  if warnings.size > limit then IO.println s!"{c.dim}… and {warnings.size - limit} more warnings{c.off}\n"
  for d in g.infos do IO.println s!"{c.dim}{d.render}{c.off}\n"
  let system := (g.nodes.filter (·.system)).size
  IO.println s!"{c.bold}{g.nodes.size}{c.off} distinct nodes ({system} system, {g.nodes.size - system} opponent) · {g.shared} shared subtrees"
  let status := if !errors.isEmpty then s!"{c.red}FAIL{c.off}" else if colour then s!"\x1b[32mPASS{c.off}" else "PASS"
  IO.println s!"{status}  {errors.size} error(s), {warnings.size} warning(s)"
  return if errors.isEmpty then 0 else 1

/-- The heading over one system's output, when there are several. -/
def label (dir : System.FilePath) (many colour : Bool) : IO Unit := do
  if many then
    let c := palette colour
    IO.println s!"{c.bold}── {systemName dir}{c.off}"

/-- `n / unit` to one decimal, rounded as Python's `f"{x:.1f}"` rounds it. -/
def tenths (n unit : Nat) : String :=
  let q := n * 10 / unit
  let r := n * 10 % unit
  let q := if 2 * r > unit || (2 * r == unit && q % 2 == 1) then q + 1 else q
  s!"{q / 10}.{q % 10}"

/-- A size in bytes as people read it: `512B`, `14.1KB`, `3.2MB`. -/
def fmtBytes (n : Nat) : String :=
  if n < 1024 then s!"{n}B"
  else if n < 1024 ^ 2 then tenths n 1024 ++ "KB"
  else tenths n (1024 ^ 2) ++ "MB"

end Bid.Cli
