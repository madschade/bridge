import Bid.Build.Graph
import Bid.Build.When

/-!
# The artifacts

In: a system's graph and its header (id, name, summary). Out, in a directory:

- `graph.json`: the header, the roots, and each node once, numbered in walk
  order (`Graph.walkOrder`), its children by number.
- `bids.json`: one row per auction the system reaches, in walk order, each
  before its children: what its last call means, and the auction as calls
  joined by `/`. One row per line.
- `bids.db`: the rows as a SQLite table, written by the `sqlite3` command.
-/

namespace Bid.Build

open Bid

structure Header where
  id : String
  name : String
  summary : String

def Header.json (h : Header) : Json :=
  .obj [("id", .str h.id), ("name", .str (if h.name.isEmpty then h.id else h.name)), ("summary", .str h.summary)]

def Suit.symbol : Suit → String
  | .clubs => "♣" | .diamonds => "♦" | .hearts => "♥" | .spades => "♠"

/-- A call as people read it: `2♣`, `1NT`, `Pass`, `X`, `XX`. -/
def callDisplay : Call → String
  | .bid b => s!"{b.level}" ++ match b.strain with
    | .suit s => Suit.symbol s
    | .notrump => "NT"
  | .pass => "Pass"
  | .double => "X"
  | .redouble => "XX"

def callJson : Call → Json
  | .bid b => .obj [("kind", .str "bid"), ("level", .int b.level),
      ("strain", .str (match b.strain with | .suit s => suitLetter s | .notrump => "N"))]
  | .pass => .obj [("kind", .str "pass")]
  | .double => .obj [("kind", .str "double")]
  | .redouble => .obj [("kind", .str "redouble")]

def callKind : Call → String
  | .pass => "pass" | .bid _ => "bid" | .double => "double" | .redouble => "redouble"

namespace Node

def meaning (n : Node) : Meaning := n.rule.meaning

def display (n : Node) : String := if n.meaning.alias.isEmpty then callDisplay n.call else n.meaning.alias

/-- Its `when`: the catch-all's is `{}`, which a reader reaches only when no
other call fits. -/
def when (n : Node) : Json := if n.catchAll then .obj [] else whenJson n.needs

/-- What it says besides its call and `when`, each left out when empty. -/
def details (n : Node) : List (String × Json) :=
  let m := n.meaning
  (if m.denies.isEmpty then [] else [("denies", Json.strs m.denies)]) ++
  (if m.why.isEmpty then [] else [("why", .str m.why)]) ++
  (if m.convention.isEmpty then [] else [("conventionId", .str m.convention)]) ++
  (if m.instruction.isEmpty then [] else [("instruction", .str m.instruction)]) ++
  (if n.priority == 0 then [] else [("priority", .int n.priority)])

/-- Its entry in `graph.json`: its call by segment, and its `when`, display
and promises only where they say something. -/
def graphRow (n : Node) (number : Array (Option Nat)) : Json :=
  let when := n.when
  .obj <| [("call", .str n.call.segment)] ++
    (if when == .obj [] then [] else [("when", when)]) ++
    (if n.display == callDisplay n.call then [] else [("display", .str n.display)]) ++
    (if n.meaning.shows.isEmpty then [] else [("promises", Json.strs n.meaning.shows)]) ++
    n.details ++
    (if n.children.isEmpty then [] else
      [("next", .arr (n.children.toList.map fun c => .str (toString (number[c]!.getD 0))))])

/-- What its call means, as `bids.json` and `meanings.json` write it. Whose
seat the call is goes unwritten: seats alternate, so a reader works it out from
the path. -/
def meaningFields (n : Node) : List (String × Json) :=
  [("call", callJson n.call), ("when", n.when), ("display", .str n.display),
    ("promises", Json.strs n.meaning.shows)] ++ n.details

/-- Its row in `bids.json`, under `path`. -/
def row (n : Node) (path : String) : Json := .obj (n.meaningFields ++ [("path", .str path)])

end Node

def writeGraph (path : System.FilePath) (h : Header) (g : Graph) : IO Unit := do
  let (order, number) := g.walkOrder
  IO.FS.withFile path .write fun f => do
    f.putStr ("{\"system\":" ++ h.json.render)
    f.putStr (",\"roots\":" ++ (Json.arr (g.roots.toList.map fun r => .str (toString (number[r]!.getD 0)))).render)
    f.putStr ",\"nodes\":{"
    for (i, k) in order.toList.zipIdx do
      if let some n := g.nodes[i]? then
        f.putStr ((if k > 0 then "," else "") ++ Json.quote (toString k) ++ ":" ++ (n.graphRow number).render)
    f.putStr "}}\n"

/-- Each auction the graph reaches, in walk order (each before its children,
siblings in the graph's order): its path and its last node; at most `cap` of
them, when given. Where the cap stopped the walk, if it did. -/
def Graph.rows (g : Graph) (cap : Option Nat) (visit : String → Node → IO Unit) : IO (Option Nat) := do
  let mut stack : List (Nat × String) := g.roots.toList.map (·, "")
  let mut count := 0
  while true do
    match stack with
    | [] => break
    | (i, before) :: rest =>
      stack := rest
      if cap.any (count ≥ ·) then return some count
      let some n := g.nodes[i]? | continue
      let path := if before.isEmpty then n.call.segment else before ++ "/" ++ n.call.segment
      count := count + 1
      visit path n
      stack := n.children.toList.map (·, path) ++ stack
  return none

/-- The size of the file at `path`, in bytes. -/
def fileBytes (path : System.FilePath) : IO Nat := return (← path.metadata).byteSize.toNat

/-- `bids.json`, the rows one to a line: how many, and where the cap stopped
them, if it did. -/
def writeRows (path : System.FilePath) (g : Graph) (cap : Option Nat := none) : IO (Nat × Option Nat) := do
  let count ← IO.mkRef 0
  let cut ← IO.FS.withFile path .write fun f => do
    let cut ← g.rows cap fun p n => do
      f.putStr ((if (← count.get) == 0 then "[\n" else ",\n") ++ (n.row p).render)
      count.modify (· + 1)
    f.putStr (if (← count.get) == 0 then "[]\n" else "\n]\n")
    return cut
  return (← count.get, cut)

def schema : String := "
CREATE TABLE bids (
  path          TEXT PRIMARY KEY,
  parent_path   TEXT NOT NULL,
  ordinal       INTEGER NOT NULL,
  call_kind     TEXT NOT NULL,
  call_level    INTEGER,
  call_strain   TEXT,
  display       TEXT NOT NULL,
  why           TEXT,
  followup      TEXT,
  convention_id TEXT,
  instruction   TEXT,
  priority      INTEGER,
  when_json     TEXT NOT NULL,
  promises_json TEXT NOT NULL,
  denies_json   TEXT
);
CREATE INDEX ix_parent ON bids(parent_path, ordinal);
CREATE INDEX ix_convention ON bids(convention_id) WHERE convention_id IS NOT NULL;
"

def sqlText (s : String) : String := "'" ++ s.replace "'" "''" ++ "'"
def sqlOpt (s : String) : String := if s.isEmpty then "NULL" else sqlText s

/-- `bids.db`, from the rows as SQL piped to `sqlite3`. -/
def writeDb (path : System.FilePath) (g : Graph) (cap : Option Nat := none) : IO Nat := do
  for p in [path, path.toString ++ "-wal", path.toString ++ "-shm"] do
    if ← System.FilePath.pathExists p then IO.FS.removeFile p
  let child ← IO.Process.spawn { cmd := "sqlite3", args := #[path.toString], stdin := .piped }
  let (stdin, child) ← child.takeStdin
  stdin.putStr schema
  stdin.putStrLn "BEGIN;"
  -- The next ordinal at each depth; a row starts its children's count afresh.
  let next ← IO.mkRef (#[] : Array Nat)
  let count ← IO.mkRef 0
  let _ ← g.rows cap fun p n => do
    count.modify (· + 1)
    let depth := (p.splitOn "/").length - 1
    next.modify fun a => Id.run do
      let mut a := a
      while a.size ≤ depth + 1 do a := a.push 0
      return a
    let ordinal := (← next.get)[depth]!
    next.modify fun a => (a.set! depth (ordinal + 1)).set! (depth + 1) 0
    let parent := "/".intercalate (p.splitOn "/").dropLast
    let m := n.meaning
    let (level, strain) := match n.call with
      | .bid b => (toString b.level, sqlText (match b.strain with | .suit s => suitLetter s | .notrump => "N"))
      | _ => ("NULL", "NULL")
    let values := [sqlText p, sqlText parent, toString ordinal, sqlText (callKind n.call), level, strain,
      sqlText n.display, sqlOpt m.why, "NULL", sqlOpt m.convention, sqlOpt m.instruction,
      if n.priority == 0 then "NULL" else toString n.priority,
      sqlText (n.when.render (spaced := true)), sqlText ((Json.strs m.shows).render (spaced := true)),
      if m.denies.isEmpty then "NULL" else sqlText ((Json.strs m.denies).render (spaced := true))]
    stdin.putStrLn ("INSERT INTO bids VALUES (" ++ ",".intercalate values ++ ");")
  stdin.putStrLn "COMMIT;"
  stdin.flush
  let code ← child.wait
  if code != 0 then throw (IO.userError s!"sqlite3 failed writing {path}")
  count.get

/-- What `writeAll` wrote: each file's size in bytes, the rows in `bids.json`
and `bids.db`, and where the cap stopped them, if it did. -/
structure WriteStats where
  bytesGraph : Nat
  bytesRows : Nat := 0
  rows : Nat := 0
  cappedAt : Option Nat := none
  bytesDb : Nat := 0
  dbRows : Nat := 0

/-- The artifacts, in `dir`: `graph.json`, and unless `rows` is off,
`bids.json`, and with it, unless `db` is off, `bids.db`; at most `cap` rows. -/
def writeAll (dir : System.FilePath) (h : Header) (g : Graph) (rows db : Bool := true)
    (cap : Option Nat := none) : IO WriteStats := do
  IO.FS.createDirAll dir
  writeGraph (dir / "graph.json") h g
  let mut stats : WriteStats := { bytesGraph := ← fileBytes (dir / "graph.json") }
  if rows then
    let (n, cut) ← writeRows (dir / "bids.json") g cap
    stats := { stats with bytesRows := ← fileBytes (dir / "bids.json"), rows := n, cappedAt := cut }
    if db then
      let n ← writeDb (dir / "bids.db") g cap
      stats := { stats with bytesDb := ← fileBytes (dir / "bids.db"), dbRows := n }
  return stats

end Bid.Build
