import Bid

/-!
# `bidc`, the command line

In: `bidc [--src <dir>] [--no-colour] [--jobs N] <command> ...`. Out: what the command prints, and its exit code: 0, 1 when it
failed, 2 when what was asked for is wrong (printed as `error: ...`).

Commands: `check`, `build` and `emit` (`Bid.Cli.Export`); `conform` (`Bid.Cli.Conform`); `explain` and `stats` (`Bid.Cli.Explain`); `bid` (`Bid.Cli.Choose`); `editor` (`Bid.Cli.Editor`).
-/

open Bid Bid.Surface Bid.Cli

def usage : String :=
  "usage: bidc [--src SRC] [--no-colour] [--jobs JOBS] {check,build,conform,explain,stats,emit,bid,editor} ..."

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
  | "emit" :: rest => do
    let some a ← args emitSpec rest | return 2
    cmdEmit g a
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
  | w :: _ => do
    IO.eprintln s!"{usage}\nbidc: error: argument command: invalid choice: '{w}' (choose from 'check', 'build', 'conform', 'explain', 'stats', 'emit', 'bid', 'editor')"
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
