import Bid.Cli.Args
import Bid.Cli.Common

/-!
`bidc editor install|uninstall`: `.bid` syntax highlighting in a VS Code-family
editor.

In: the editor (`--editor`, or `--extensions-dir`). Out: `editors/vscode/`
linked into the editor's extensions as `<publisher>.<name>-<version>` (or
copied, `--copy`), or removed from it. What is there and not this extension is
left alone.
-/

namespace Bid.Cli

open Bid Bid.Surface

/-- Where each editor loads unpacked extensions from, under the home directory. -/
def editorDirs : List (String × System.FilePath) :=
  [("cursor", ".cursor" / "extensions"), ("insiders", ".vscode-insiders" / "extensions"),
   ("vscode", ".vscode" / "extensions"), ("vscodium", ".vscode-oss" / "extensions")]

/-- The extension: `editors/vscode/` beside the compiler's sources. -/
def editorExtension : IO System.FilePath := return (← compilerRoot) / "editors" / "vscode"

/-- The string fields at the top level of a JSON object, in order. -/
def topStrings (text : String) : List (String × String) := Id.run do
  let mut out := []
  let mut depth := 0
  let mut str : Option String := none
  let mut escaped := false
  let mut key : Option String := none
  let mut afterColon := false
  for c in text.toList do
    match str with
    | some s =>
      if escaped then
        str := some (s.push c)
        escaped := false
      else if c == '\\' then escaped := true
      else if c == '"' then
        str := none
        if depth == 1 then
          if afterColon then
            if let some k := key then out := out ++ [(k, s)]
            key := none
            afterColon := false
          else key := some s
      else str := some (s.push c)
    | none =>
      if c == '"' then str := some ""
      else if c == '{' || c == '[' then
        depth := depth + 1
        if depth > 1 then
          key := none
          afterColon := false
      else if c == '}' || c == ']' then depth := depth - 1
      else if c == ':' && depth == 1 then afterColon := key.isSome
      else if c == ',' && depth == 1 then
        key := none
        afterColon := false
  return out

def editorSpec (install : Bool) : Spec :=
  { values := ["--editor", "--extensions-dir"], flags := if install then ["--copy"] else [] }

/-- `<extensions dir>/<publisher>.<name>-<version>`, the folder name VS Code
expects. -/
def extensionTarget (a : Given) : IO System.FilePath := do
  let editor := (a.get? "--editor").getD "vscode"
  let some dir := editorDirs.lookup editor
    | throw (IO.userError s!"argument --editor: invalid choice: '{editor}' (choose from {", ".intercalate (editorDirs.map fun (e, _) => s!"'{e}'")})")
  let fields := topStrings (← IO.FS.readFile ((← editorExtension) / "package.json"))
  let field (k : String) := (fields.lookup k).getD ""
  let base ← match a.get? "--extensions-dir" with
    | some d => pure (d : System.FilePath)
    | none => return (((← IO.getEnv "HOME").getD "") : System.FilePath) / dir
  return base / s!"{field "publisher"}.{field "name"}-{field "version"}"

/-- Is there something at `p`, a link that leads nowhere included? -/
def present (p : System.FilePath) : IO Bool := do
  try
    let _ ← p.symlinkMetadata
    return true
  catch _ => return false

def isLink (p : System.FilePath) : IO Bool := do
  try return (← p.symlinkMetadata).type == .symlink
  catch _ => return false

/-- A link to this checkout's extension, or a copy of one. -/
def isOurs (p : System.FilePath) : IO Bool := do
  if ← isLink p then
    try return (← IO.FS.realPath p) == (← IO.FS.realPath (← editorExtension))
    catch _ => return false
  return (← p.isDir) && (← (p / "syntaxes" / "bid.tmLanguage.json").pathExists)

def removeInstalled (p : System.FilePath) : IO Unit := do
  if ← isLink p then IO.FS.removeFile p else IO.FS.removeDirAll p

/-- `src`, a directory, copied to `dest`. -/
partial def copyTree (src dest : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dest
  for e in ← src.readDir do
    if ← e.path.isDir then copyTree e.path (dest / e.fileName)
    else IO.FS.writeBinFile (dest / e.fileName) (← IO.FS.readBinFile e.path)

def cmdEditorInstall (a : Given) : IO UInt32 := do
  let target ← extensionTarget a
  let ext ← editorExtension
  let editor := (a.get? "--editor").getD "vscode"
  let some parent := target.parent | sourceError s!"{target} has no parent"
  if !(← parent.pathExists) then
    sourceError s!"{parent} does not exist" s!"is {editor} installed? pass --editor or --extensions-dir"
  if ← present target then
    if !(← isOurs target) then sourceError s!"{target} exists and is not this extension; leaving it"
    removeInstalled target
  let how ← if a.has "--copy" then do
      copyTree ext target
      pure "copied"
    else do
      -- The standard library reads links but cannot make one.
      let r ← IO.Process.output { cmd := "ln", args := #["-s", ext.toString, target.toString] }
      if r.exitCode != 0 then throw (IO.userError r.stderr.trimAscii.toString)
      pure "linked"
  IO.println s!"{how} {target}\n  -> {ext}"
  IO.println "reload the editor window (Developer: Reload Window) to pick it up"
  return 0

def cmdEditorUninstall (a : Given) : IO UInt32 := do
  let target ← extensionTarget a
  if !(← present target) then
    IO.println s!"not installed: {target}"
    return 0
  if !(← isOurs target) then sourceError s!"{target} is not this extension; leaving it"
  removeInstalled target
  IO.println s!"removed {target}"
  return 0

end Bid.Cli
