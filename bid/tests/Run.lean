/-!
The compiler's tests: golden cases, each a `bidc` command line and what it must
print.

In: `tests/golden/<suite>/<group>/<case>/`, each holding `args`, one argument a
line, and `expected`: what `bidc` writes to stdout, then to stderr, then
`exit <code>`. In `args`, `{case}` is the case's folder, `{bid}` the
compiler's (`bid/`), and `{out}` an empty folder for the command to write in;
a case with a `files/` folder also needs each file in it to be in `{out}`, the
same. `HOME` is `{out}` too, so no case touches the real one. Inputs a case needs (`.bid` sources, systems, `.conf` files) sit in its
folder.

A README code block marked `<!-- output of tests/golden/<suite>/<group>/<case> -->`
quotes that case's output; with the `fast` suite, each such block must be in
the case's `expected`.

Out: a line for each case or quote that fails, and a count; exit 1 if any fails.

    lake test                   the `fast` suite
    lake exe bidtest systems    the `systems` suite: whole systems, minutes
    lake exe bidtest --bless S  rewrite suite S's `expected` and `files/` from
                                what `bidc` does now
-/

/-- The compiler's folder: the one above `.lake/build/bin/`. -/
def bidRoot : IO System.FilePath := do
  let app ← IO.appPath
  let some root := app.parent >>= (·.parent) >>= (·.parent) >>= (·.parent)
    | throw (IO.userError s!"no compiler folder above {app}")
  return root

/-- The folders in `dir`, in name order. -/
def subdirs (dir : System.FilePath) : IO (Array System.FilePath) := do
  if !(← dir.isDir) then return #[]
  let ds ← (← dir.readDir).filterM fun e => e.path.isDir
  return (ds.map (·.path)).qsort (·.toString < ·.toString)

/-- Every file under `dir`, at any depth, relative to it, in path order. -/
partial def filesUnder (dir : System.FilePath) (rel : System.FilePath := "") : IO (Array System.FilePath) := do
  let mut out := #[]
  for e in ← (dir / rel).readDir do
    let r := if rel.toString.isEmpty then (e.fileName : System.FilePath) else rel / e.fileName
    if ← e.path.isDir then out := out ++ (← filesUnder dir r) else out := out.push r
  return out.qsort (·.toString < ·.toString)

/-- `text` with each placeholder filled in. -/
def fill (text : String) (case bid out : System.FilePath) : String :=
  ((text.replace "{case}" case.toString).replace "{bid}" bid.toString).replace "{out}" out.toString

/-- What `bidc` printed and how it exited, as `expected` holds it: the
folder written to named `{out}`, as given or resolved, which differs from run
to run, and the compiler's `{bid}`. -/
def transcript (r : IO.Process.Output) (out real bid : System.FilePath) : String :=
  (((r.stdout ++ r.stderr ++ s!"exit {r.exitCode}\n").replace real.toString "{out}").replace out.toString "{out}").replace bid.toString "{bid}"

/-- Runs one case: none if it passes, else why not. With `bless`, its
`expected` and `files/` are rewritten instead. -/
def runCase (bidc bid case : System.FilePath) (bless : Bool) : IO (Option String) := do
  let lines := ((← IO.FS.readFile (case / "args")).splitOn "\n").filter (· ≠ "")
  IO.FS.withTempDir fun out => do
    let args := lines.toArray.map (fill · case bid out)
    let r ← IO.Process.output { cmd := bidc.toString, args, cwd := some case, env := #[("HOME", some out.toString)] }
    let got := transcript r out (← IO.FS.realPath out) bid
    let files := case / "files"
    if bless then
      IO.FS.writeFile (case / "expected") got
      if ← files.isDir then
        for f in ← filesUnder files do
          IO.FS.writeBinFile (files / f) (← IO.FS.readBinFile (out / f))
      return none
    let want ← IO.FS.readFile (case / "expected")
    if got != want then
      let (wl, gl) := (want.splitOn "\n", got.splitOn "\n")
      let first := (List.range (max wl.length gl.length)).find? fun i => wl[i]? != gl[i]?
      let at_ := first.getD 0
      return some s!"line {at_ + 1}:\n      want: {wl[at_]?.getD "(end)"}\n      got:  {gl[at_]?.getD "(end)"}"
    if ← files.isDir then
      for f in ← filesUnder files do
        let some _ ← (some <$> (out / f).symlinkMetadata) <|> pure none
          | return some s!"{f}: not written"
        if (← IO.FS.readBinFile (files / f)) != (← IO.FS.readBinFile (out / f)) then
          return some s!"{f}: differs"
    return none

/-- The marker before a README code block that quotes a case's output:
`<!-- output of tests/golden/<suite>/<group>/<case> -->`. -/
def quotePrefix : String := "<!-- output of "

/-- The code blocks of a Markdown text that quote a case's output: each the
case's folder, relative to the compiler's, and the block's text. -/
def quotedBlocks (text : String) : List (String × String) := Id.run do
  let lines := (text.splitOn "\n").toArray
  let mut out := []
  for i in [0:lines.size] do
    let line := lines[i]!.trimAscii.toString
    if !(line.startsWith quotePrefix && line.endsWith " -->") then continue
    let case := ((line.drop quotePrefix.length).dropEnd " -->".length).toString
    if !(lines[i + 1]?.getD "").startsWith "```" then continue
    let body := ((lines.toList.drop (i + 2)).takeWhile (!·.startsWith "```"))
    out := out ++ [(case, "\n".intercalate body ++ "\n")]
  return out

/-- Each README code block that quotes a case's output, held to what the
case expects: how many there are, and why each that fails does. -/
def checkQuotes (bid : System.FilePath) : IO (Nat × List String) := do
  let mut why := []
  let mut n := 0
  for readme in [bid / "README.md", bid / ".." / "README.md"] do
    for (case, body) in quotedBlocks (← IO.FS.readFile readme) do
      n := n + 1
      let expected := bid / case / "expected"
      if !(← expected.pathExists) then
        why := why ++ [s!"{readme}: no case {case}"]
      else if ((← IO.FS.readFile expected).splitOn body).length < 2 then
        why := why ++ [s!"{readme}: the block quoting {case} is not in its output"]
  return (n, why)

def main (argv : List String) : IO UInt32 := do
  let bless := argv.contains "--bless"
  let suites := match argv.filter (· != "--bless") with
    | [] => ["fast"]
    | ss => ss
  let bid ← bidRoot
  let bidc := bid / ".lake" / "build" / "bin" / "bidc"
  -- Every case, started at once; the pool runs as many as there are cores.
  let mut started : Array (String × Task (Except IO.Error (Option String))) := #[]
  for (suite : String) in suites do
    let groups ← subdirs (bid / "tests" / "golden" / (suite : System.FilePath))
    if groups.isEmpty then
      IO.eprintln s!"no suite {suite} in tests/golden"
      return 2
    for group in groups do
      for case in ← subdirs group do
        let name := s!"{suite}/{group.fileName.getD ""}/{case.fileName.getD ""}"
        started := started.push (name, ← IO.asTask (runCase bidc bid case bless))
  let mut failed := 0
  let mut count := started.size
  for (name, t) in started do
    let why ← match ← IO.wait t with
      | .ok r => pure r
      | .error e => pure (some (toString e))
    if let some why := why then
      failed := failed + 1
      IO.println s!"FAIL  {name}\n      {why}"
  -- README blocks that quote a case's output, held to it.
  if !bless && suites.contains "fast" then
    let (n, whys) ← checkQuotes bid
    count := count + n
    for why in whys do
      failed := failed + 1
      IO.println s!"FAIL  {why}"
  let verb := if bless then "blessed" else "passed"
  IO.println s!"{if failed == 0 then "PASS" else "FAIL"}  {count - failed} of {count} {verb}"
  return if failed == 0 then 0 else 1
