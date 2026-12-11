import Bid.Build.Write
import Bid.Build.Sha256

/-!
# The sharded format

In: a system's graph, and the name of the export it is made from. Out, in a
directory, the rows of `bids.json` split into files a browser fetches:

- `meanings.json`: each distinct meaning (a row without its path) once.
- `nodes/<k>.json`: `shardSize` nodes per file, node `k * shardSize + i` its
  entry `i`: `[meaning, ...children]`. Nodes are rows in walk order, each before
  its children, so a node's children are almost always in its own file.
- `index.json`: the roots, how many nodes, the shard size, totals, a `version`
  (the first 16 hex digits of the SHA-256 of `meanings.json` and every shard,
  in order) and `source`, the export's name. Written last, so a reader that
  sees it finds the files it names.

`bidreader.shards` reads them.
-/

namespace Bid.Build

/-- Nodes per shard file, unless `--shard-size` sets another. -/
def shardSize : Nat := 1024

/-- What the sharded files hold. -/
structure WebStats where
  nodes : Nat
  meanings : Nat
  shards : Nat
  bytesMeanings : Nat
  bytesNodes : Nat
  version : String

/-- The path a row's parent has: all but its last call. -/
def parentOf (path : String) : String := "/".intercalate (path.splitOn "/").dropLast

/-- `text` written to `path` through a file beside it, so a reader never sees
it half written. -/
def replaceFile (path : System.FilePath) (text : String) : IO Unit := do
  let tmp : System.FilePath := path.toString ++ ".tmp"
  IO.FS.writeFile tmp text
  IO.FS.rename tmp path

def removeTree (p : System.FilePath) : IO Unit := do
  if ← p.pathExists then IO.FS.removeDirAll p

/-- The sharded files of `g` in `dest`, `size` nodes per shard; at most `cap`
nodes, when given. -/
def writeWeb (dest : System.FilePath) (g : Graph) (source : String) (size : Nat := shardSize)
    (cap : Option Nat := none) :
    IO WebStats := do
  let ids ← IO.mkRef ({} : Std.HashMap String Nat)
  let meanings ← IO.mkRef (#[] : Array String)
  let meaningOf ← IO.mkRef (#[] : Array Nat)
  let children ← IO.mkRef (#[] : Array (Array Nat))
  let roots ← IO.mkRef (#[] : Array Nat)
  -- The rows on the way to the current one: each path and its node.
  let ancestors ← IO.mkRef (#[] : Array (String × Nat))
  let maxDepth ← IO.mkRef 0
  let _ ← g.rows cap fun path n => do
    let text := (Json.obj n.meaningFields).render
    let m ← match (← ids.get)[text]? with
      | some m => pure m
      | none => do
        let m := (← meanings.get).size
        ids.modify (·.insert text m)
        meanings.modify (·.push text)
        pure m
    let node := (← meaningOf.get).size
    meaningOf.modify (·.push m)
    children.modify (·.push #[])
    let parent := parentOf path
    ancestors.modify fun a => Id.run do
      let mut a := a
      while !a.isEmpty && a.back!.1 != parent do a := a.pop
      return a
    if parent.isEmpty then roots.modify (·.push node)
    else
      match (← ancestors.get).back? with
      | none => throw (IO.userError s!"{path}: its parent row does not precede it")
      | some (_, p) => children.modify fun c => c.modify p (·.push node)
    ancestors.modify (·.push (path, node))
    maxDepth.modify (max · (← ancestors.get).size)
  let meaningOf ← meaningOf.get
  let children ← children.get
  let total := meaningOf.size
  if total == 0 then throw (IO.userError "no rows to write")
  let meaningsText := "[" ++ ",".intercalate (← meanings.get).toList ++ "]"
  let mut hashed := meaningsText.toUTF8
  let mut shards : Array String := #[]
  let mut leaves := 0
  for k in [0:(total + size - 1) / size] do
    let mut entries : Array String := #[]
    for node in [k * size:min ((k + 1) * size) total] do
      let kids := children[node]!
      if kids.isEmpty then leaves := leaves + 1
      entries := entries.push ("[" ++ ",".intercalate ((meaningOf[node]! :: kids.toList).map toString) ++ "]")
    let text := "[" ++ ",".intercalate entries.toList ++ "]"
    hashed := hashed ++ text.toUTF8
    shards := shards.push text
  let version := String.ofList ((Sha256.hex hashed).toList.take 16)
  let rootIds : List Json := (← roots.get).toList.map fun r => Json.int (Int.ofNat r)
  let index : Json := .obj [("version", .str version), ("source", .str source),
    ("roots", .arr rootIds), ("nodes", .int total), ("shardSize", .int size),
    ("stats", .obj [("nodes", .int total), ("leaves", .int leaves), ("maxDepth", .int (← maxDepth.get))])]
  IO.FS.createDirAll dest
  let fresh := dest / "nodes.tmp"
  removeTree fresh
  IO.FS.createDirAll fresh
  for (text, k) in shards.toList.zipIdx do IO.FS.writeFile (fresh / s!"{k}.json") text
  let old := dest / "nodes.old"
  removeTree old
  if ← (dest / "nodes").pathExists then IO.FS.rename (dest / "nodes") old
  IO.FS.rename fresh (dest / "nodes")
  removeTree old
  replaceFile (dest / "meanings.json") meaningsText
  replaceFile (dest / "index.json") index.render
  return { nodes := total, meanings := (← meanings.get).size, shards := shards.size,
           bytesMeanings := meaningsText.utf8ByteSize,
           bytesNodes := shards.foldl (· + ·.utf8ByteSize) 0, version }

end Bid.Build
