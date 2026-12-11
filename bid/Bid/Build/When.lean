import Bid.Hands
import Bid.Build.Json

/-!
# `when`

In: a constraint. Out: its `when`, the JSON an export writes for the hands a
call needs.

The terms are first put in normal form: in each term, the ranges on one
quantity are intersected and repeated comparisons dropped; a term whose ranges
do not meet is dropped; repeated terms are dropped, the first kept. Then
what every term has in common is written at the top level, and the rest as
choices that vary independently: one choice as `anyOf`, several as `allOf` of
`anyOf`s. A case a broader case covers is left out. The hands admitted are the
same.
-/

namespace Bid.Build

open Bid

/-- What an atom bounds: a metric, where honours are, a suit comparison, or a
note. -/
inductive Quantity where
  | metric (m : Metric)
  | placed (p : Placed)
  | longer (l : Longer)
  | note (text : String)
  deriving DecidableEq, Repr

instance : Inhabited Quantity := ⟨.metric .hcp⟩

/-- A quantity and its range; a comparison or a note has none. -/
abbrev Atom := Quantity × Option Range

def suitLetter (s : Suit) : String := String.singleton s.letter

def suitOrder : Suit → Nat
  | .clubs => 0 | .diamonds => 1 | .hearts => 2 | .spades => 3

namespace Quantity

/-- Where a bound falls in a term: by kind of metric, then by suit. -/
def place : Quantity → Nat × Int
  | metric .hcp => (0, -1)
  | metric .totalPoints => (1, -1)
  | metric (.supportPoints t) => (2, suitOrder t)
  | metric .ruleOf20 => (3, -1)
  | metric (.length s) => (4, suitOrder s)
  | metric .shortness => (5, -1)
  | metric .doubletons => (6, -1)
  | metric .aces => (7, -1)
  | metric .kings => (8, -1)
  | metric .queensJacks => (9, -1)
  | placed (.top s) => (10, suitOrder s)
  | placed (.ak s) => (11, suitOrder s)
  | placed (.sideAk t) => (12, suitOrder t)
  | longer _ => (13, -1)
  | note _ => (14, -1)

/-- The fixed order factoring reads quantities in: by name, then suit. -/
def name : Quantity → List String
  | metric .hcp => ["hcp", ""]
  | metric .totalPoints => ["tp", ""]
  | metric (.supportPoints t) => ["sp", suitLetter t]
  | metric .ruleOf20 => ["r20", ""]
  | metric (.length s) => ["len", suitLetter s]
  | metric .shortness => ["short", ""]
  | metric .doubletons => ["dbl", ""]
  | metric .aces => ["aces", ""]
  | metric .kings => ["kings", ""]
  | metric .queensJacks => ["qj", ""]
  | placed (.top s) => ["top", suitLetter s]
  | placed (.ak s) => ["ak", suitLetter s]
  | placed (.sideAk t) => ["sideak", suitLetter t]
  | longer l => ["longer", suitLetter l.longer, suitLetter l.shorter, if l.orEqual then "=" else ""]
  | note text => ["note", text]

end Quantity

def lexLt : List String → List String → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a == b then lexLt as bs else a < b

def placeLt (a b : Nat × Int) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)

/-- A comparison as text, `H>S` or `H>=S`: the order comparisons are written in. -/
def longerText (l : Longer) : String :=
  suitLetter l.longer ++ (if l.orEqual then ">=" else ">") ++ suitLetter l.shorter

/-- A set of atoms, in one fixed order so equal sets are equal lists: by
quantity, each held once. -/
def canon (xs : List Atom) : List Atom :=
  (xs.toArray.qsort fun a b => lexLt a.1.name b.1.name).toList

def dedupe {α} [BEq α] (xs : List α) : List α :=
  xs.foldl (init := []) fun acc x => if acc.contains x then acc else acc ++ [x]

def Range.meet (a b : Range) : Option Range :=
  let lo := match a.min, b.min with
    | some x, some y => some (max x y) | some x, none => some x | none, y => y
  let hi := match a.max, b.max with
    | some x, some y => some (min x y) | some x, none => some x | none, y => y
  match lo, hi with
  | some l, some h => if l > h then none else some ⟨lo, hi⟩
  | _, _ => some ⟨lo, hi⟩

/-- A term's atoms in normal form: each quantity's ranges intersected, each
comparison and note once. None if two ranges on one quantity do not meet. -/
def normalTerm (t : Term) : Option (List Atom) := do
  let ranged : List (Quantity × Range) :=
    t.bounds.map (fun b => (.metric b.metric, b.range)) ++ t.placed.map fun (p, r) => (.placed p, r)
  let mut merged : List (Quantity × Range) := []
  for (q, r) in ranged do
    match merged.lookup q with
    | none => merged := merged ++ [(q, r)]
    | some held =>
      let m ← Range.meet held r
      merged := merged.map fun (q', r') => if q' == q then (q', m) else (q', r')
  let longer := dedupe t.longer
  return canon (merged.map (fun (q, r) => (q, some r)) ++ longer.map (fun l => (.longer l, none)) ++
    (dedupe t.notes).map fun n => (.note n, none))

/-- A constraint's terms in normal form. -/
def normalTerms (k : Constraint) : List (List Atom) := dedupe (k.terms.filterMap normalTerm)

def limitsJson (r : Range) : List (String × Json) :=
  (r.min.map fun v => ("min", Json.int v)).toList ++ (r.max.map fun v => ("max", Json.int v)).toList

/-- A term's `when`: its bounds in metric order, each kind of metric under its
key, then its comparisons, then its notes. -/
def termJson (atoms : List Atom) : Json := Id.run do
  let ranged := (atoms.filterMap fun (q, r) => r.map (q, ·)).toArray.qsort
    (fun a b => placeLt a.1.place b.1.place) |>.toList
  let mut out : List (String × Json) := []
  let mut perSuit : List (String × List (String × Json)) := []
  let flush (out : List (String × Json)) (perSuit : List (String × List (String × Json))) :=
    out ++ perSuit.map fun (k, kvs) => (k, Json.obj kvs)
  let mut lastKind : Nat := 99
  for (q, r) in ranged do
    let kind := q.place.1
    if kind != lastKind then
      out := flush out perSuit
      perSuit := []
      lastKind := kind
    let lim := Json.obj (limitsJson r)
    let trumped (t : Suit) := Json.obj (("trump", Json.str (suitLetter t)) :: limitsJson r)
    match q with
    | .metric .hcp => out := out ++ [("hcp", lim)]
    | .metric .totalPoints => out := out ++ [("totalPoints", lim)]
    | .metric (.supportPoints t) => out := out ++ [("supportPoints", trumped t)]
    | .metric .ruleOf20 => out := out ++ [("ruleOf20", lim)]
    | .metric (.length s) => perSuit := [("length", ((perSuit.lookup "length").getD []) ++ [(suitLetter s, lim)])]
    | .metric .shortness => out := out ++ [("shortness", lim)]
    | .metric .doubletons => out := out ++ [("doubletons", lim)]
    | .metric .aces => out := out ++ [("aces", lim)]
    | .metric .kings => out := out ++ [("kings", lim)]
    | .metric .queensJacks => out := out ++ [("qj", lim)]
    | .placed (.top s) => perSuit := [("top", ((perSuit.lookup "top").getD []) ++ [(suitLetter s, lim)])]
    | .placed (.ak s) => perSuit := [("ak", ((perSuit.lookup "ak").getD []) ++ [(suitLetter s, lim)])]
    | .placed (.sideAk t) => out := out ++ [("sideAk", trumped t)]
    | .longer _ | .note _ => pure ()
  out := flush out perSuit
  let longer := (atoms.filterMap fun (q, _) => match q with | .longer l => some l | _ => none).toArray.qsort
    (fun a b => longerText a < longerText b) |>.toList
  if !longer.isEmpty then
    out := out ++ [("longer", Json.arr (longer.map fun l =>
      Json.obj ([("longer", Json.str (suitLetter l.longer)), ("shorter", Json.str (suitLetter l.shorter))] ++
        if l.orEqual then [("orEqual", Json.bool true)] else [])))]
  let notes := atoms.filterMap fun (q, _) => match q with | .note n => some n | _ => none
  if !notes.isEmpty then out := out ++ [("notes", Json.strs notes)]
  return Json.obj out

def project (t : List Atom) (keys : List Quantity) : List Atom := t.filter fun a => keys.contains a.1

/-- Are the terms every combination of their projections on the groups? -/
def isProduct (terms : List (List Atom)) (groups : List (List Quantity)) : Bool :=
  let count := groups.foldl (init := 1) fun n g => n * (dedupe (terms.map (project · g))).length
  count == terms.length

/-- The quantities in groups that vary independently. Two are put together
when the terms tie them; if the groups found are not independent as a whole,
everything is one group. -/
def groups (terms : List (List Atom)) : List (List Quantity) := Id.run do
  let keys := (dedupe (terms.flatMap (·.map (·.1)))).toArray.qsort (fun a b => lexLt a.name b.name) |>.toList
  let mut parent : List (Quantity × Quantity) := keys.map fun k => (k, k)
  let find (parent : List (Quantity × Quantity)) (k : Quantity) : Quantity := Id.run do
    let mut k := k
    for _ in parent do
      match parent.lookup k with
      | some p => if p == k then break else k := p
      | none => break
    return k
  for i in [0:keys.length] do
    for j in [i+1:keys.length] do
      let a := keys[i]!
      let b := keys[j]!
      if find parent a == find parent b then continue
      let pab := dedupe (terms.map (project · [a, b]))
      if !isProduct pab [[a], [b]] then
        let rb := find parent b
        let ra := find parent a
        parent := parent.map fun (k, p) => if k == rb then (k, ra) else (k, p)
  let mut byRoot : List (Quantity × List Quantity) := []
  for k in keys do
    let r := find parent k
    match byRoot.lookup r with
    | some g => byRoot := byRoot.map fun (r', g') => if r' == r then (r', g ++ [k]) else (r', g')
    | none => byRoot := byRoot ++ [(r, [k])]
  let gs := byRoot.map (·.2)
  return if isProduct terms gs then gs else [keys]

/-- Does every hand `narrow` admits meet `broad`: is each of `broad`'s bounds
one `narrow` meets at least as tightly? -/
def within (narrow broad : List Atom) : Bool :=
  broad.all fun (q, bound) =>
    match narrow.lookup q with
    | none => false
    | some held =>
      match bound, held with
      | some b, some h =>
        (b.min.isNone || (h.min.isSome && h.min.get! ≥ b.min.get!)) &&
          (b.max.isNone || (h.max.isSome && h.max.get! ≤ b.max.get!))
      | _, _ => true

/-- The terms less any a broader one admits. -/
def dropCovered (terms : List (List Atom)) : List (List Atom) :=
  let indexed := terms.zipIdx
  indexed.filterMap fun (t, i) =>
    let covered := indexed.any fun (u, j) => j != i && within t u && (!within u t || j < i)
    if covered then none else some t

/-- The `when` of a constraint. One with no term admits no hand, and is
written as a range no hand meets. -/
def whenJson (k : Constraint) : Json :=
  let terms := dropCovered (normalTerms k)
  match terms with
  | [] => Json.obj [("hcp", Json.obj [("min", Json.int 99)]), ("notes", Json.strs ["unsatisfiable"])]
  | first :: _ =>
    let shared := first.filter fun a => terms.all (·.contains a)
    let rest := dedupe (terms.map fun t => t.filter fun a => !shared.contains a)
    let choices := if rest.length > 1 then
        (groups rest).map fun g => (dedupe (rest.map (project · g))).map termJson
      else []
    match termJson shared, choices with
    | .obj kvs, [one] => .obj (kvs ++ [("anyOf", .arr one)])
    | .obj kvs, _ :: _ :: _ => .obj (kvs ++ [("allOf", .arr (choices.map fun cs => .obj [("anyOf", .arr cs)]))])
    | j, _ => j

end Bid.Build
