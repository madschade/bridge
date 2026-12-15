import Bid.Hands
import Bid.Build.Json

/-!
# `when`

In: a constraint. Out: its `when` (`whenOf`), the hands a call needs as the
runtimes read them (`When`, `When.admits`), and the JSON an export writes of it
(`whenJson`).

The terms are first put in normal form: in each term, the ranges on one
quantity are intersected and repeated comparisons dropped; a term whose ranges
do not meet is dropped; repeated terms are dropped, the first kept. Then
what every term has in common is written at the top level, and the rest as
choices that vary independently: one choice as `anyOf`, several as `allOf` of
`anyOf`s, where every way to take one case of each choice covers a term
(`factors`); otherwise the rest as one `anyOf`. A case a broader case covers
is left out. A second bound on a key goes in `allOf`. The hands admitted are
the same (`Build/WhenLemmas.lean`).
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

def placeLt (a b : Nat × Int) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)

def lexLt : List String → List String → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a == b then lexLt as bs else a < b

/-- A comparison as text, `H>S` or `H>=S`: the order comparisons are written in. -/
def longerText (l : Longer) : String :=
  suitLetter l.longer ++ (if l.orEqual then ">=" else ">") ++ suitLetter l.shorter

/-- A set of atoms, in one fixed order so equal sets are equal lists: by
quantity, each held once. -/
def canon (xs : List Atom) : List Atom :=
  xs.mergeSort fun a b => !lexLt b.1.name a.1.name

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

/-- `x` with range `m` if it is on `q`. -/
def setRange (q : Quantity) (m : Range) (x : Quantity × Range) : Quantity × Range :=
  if x.1 == q then (x.1, m) else x

/-- `merged` with the range `x.2` on `x.1` intersected in, or added if
`merged` has none on it. None if the ranges do not meet. -/
def mergeRange (merged : List (Quantity × Range)) (x : Quantity × Range) : Option (List (Quantity × Range)) :=
  match merged.lookup x.1 with
  | none => some (merged ++ [x])
  | some held => (Range.meet held x.2).map fun m => merged.map (setRange x.1 m)

/-- A term's ranges, each on its quantity. -/
def ranged (t : Term) : List (Quantity × Range) :=
  t.bounds.map (fun b => (.metric b.metric, b.range)) ++ t.placed.map fun x => (.placed x.1, x.2)

/-- A term's atoms in normal form: each quantity's ranges intersected, each
comparison and note once. None if two ranges on one quantity do not meet. -/
def normalTerm (t : Term) : Option (List Atom) := do
  let merged ← (ranged t).foldlM mergeRange []
  return canon (merged.map (fun x => (x.1, some x.2)) ++ (dedupe t.longer).map (fun l => (.longer l, none)) ++
    (dedupe t.notes).map fun n => (.note n, none))

/-- A constraint's terms in normal form. -/
def normalTerms (k : Constraint) : List (List Atom) := dedupe (k.terms.filterMap normalTerm)

/-- A `when` as the runtimes read it (`bridgetypes/when.py`): a range for
each key, per suit for those by suit, the trump with those counted for one,
the comparisons, the notes, the cases of `anyOf` and the groups of `allOf`.
A key left out holds for every hand. -/
structure When where
  hcp : Option Range := none
  totalPoints : Option Range := none
  supportPoints : Option (Suit × Range) := none
  ruleOf20 : Option Range := none
  length : Suit → Option Range := fun _ => none
  shortness : Option Range := none
  doubletons : Option Range := none
  aces : Option Range := none
  kings : Option Range := none
  qj : Option Range := none
  top : Suit → Option Range := fun _ => none
  ak : Suit → Option Range := fun _ => none
  sideAk : Option (Suit × Range) := none
  longer : List Longer := []
  notes : List String := []
  anyOf : Option (List When) := none
  allOf : List When := []

theorem anyOf_lt {w : When} {vs : List When} {v : When} (h : w.anyOf = some vs) (hv : v ∈ vs) :
    sizeOf v < sizeOf w := by
  have := List.sizeOf_lt_of_mem hv
  cases w; simp only at h; subst h; simp only [When.mk.sizeOf_spec, Option.some.sizeOf_spec]; omega

theorem allOf_lt {w : When} {v : When} (hv : v ∈ w.allOf) : sizeOf v < sizeOf w := by
  have := List.sizeOf_lt_of_mem hv
  cases w; simp only [When.mk.sizeOf_spec]; simp only at this; omega

/-- Is `v` in the range, if there is one? -/
def inRange (v : Nat) : Option Range → Bool
  | none => true
  | some r => r.contains v

/-- Is each suit's count in its range, if it has one? -/
def inRanges (v : Suit → Nat) (rs : Suit → Option Range) : Bool := Suit.all.all fun s => inRange (v s) (rs s)

/-- Is the count for the trump in its range, if there is one? -/
def inTrumpRange (v : Suit → Nat) : Option (Suit × Range) → Bool
  | none => true
  | some (t, r) => r.contains (v t)

/-- Does a hand of class `c` with its honours at `p` meet each key of `w`
but `anyOf` and `allOf`? Notes hold for every hand. -/
def When.keysHold (w : When) (c : HandClass) (p : Placement) : Bool :=
  inRange c.hcp w.hcp && inRange c.totalPoints w.totalPoints && inTrumpRange c.supportPoints w.supportPoints &&
    inRange c.ruleOf20 w.ruleOf20 && inRanges c.length w.length && inRange c.shortest w.shortness &&
    inRange c.doubletons w.doubletons && inRange c.aces w.aces && inRange c.kings w.kings &&
    inRange c.queensJacks w.qj && inRanges (fun s => (Placed.top s).count p) w.top &&
    inRanges (fun s => (Placed.ak s).count p) w.ak && inTrumpRange (fun t => (Placed.sideAk t).count p) w.sideAk &&
    w.longer.all (·.holds c)

/-- Does a hand of class `c` with its honours at `p` meet `w`: every key it
has, one case of `anyOf`, and every group of `allOf`? As `matches` in
`bidreader/when.py` and `ts/runtime.ts`. -/
def When.admits (w : When) (c : HandClass) (p : Placement) : Bool :=
  w.keysHold c p && (match h : w.anyOf with
      | none => true
      | some vs => vs.attach.any fun ⟨v, hv⟩ =>
        have : sizeOf v < sizeOf w := anyOf_lt h hv
        v.admits c p) &&
    w.allOf.attach.all fun ⟨v, hv⟩ =>
      have : sizeOf v < sizeOf w := allOf_lt hv
      v.admits c p
termination_by w

def limitsJson (r : Range) : List (String × Json) :=
  (r.min.map fun v => ("min", Json.int v)).toList ++ (r.max.map fun v => ("max", Json.int v)).toList

/-- The key `k` with its range, if there is one. -/
def rangeKey (k : String) (r : Option Range) : List (String × Json) :=
  (r.map fun r => (k, Json.obj (limitsJson r))).toList

/-- The key `k` with the range of each suit that has one, if any does. -/
def suitsKey (k : String) (rs : Suit → Option Range) : List (String × Json) :=
  let es := Suit.all.filterMap fun s => (rs s).map fun r => (suitLetter s, Json.obj (limitsJson r))
  if es.isEmpty then [] else [(k, Json.obj es)]

/-- The key `k` with its trump and range, if there is one. -/
def trumpKey (k : String) (r : Option (Suit × Range)) : List (String × Json) :=
  (r.map fun (t, r) => (k, Json.obj (("trump", Json.str (suitLetter t)) :: limitsJson r))).toList

/-- `w` as JSON: each key it has, in a fixed order. -/
def When.toJson (w : When) : Json :=
  .obj (rangeKey "hcp" w.hcp ++ rangeKey "totalPoints" w.totalPoints ++ trumpKey "supportPoints" w.supportPoints ++
    rangeKey "ruleOf20" w.ruleOf20 ++ suitsKey "length" w.length ++ rangeKey "shortness" w.shortness ++
    rangeKey "doubletons" w.doubletons ++ rangeKey "aces" w.aces ++ rangeKey "kings" w.kings ++
    rangeKey "qj" w.qj ++ suitsKey "top" w.top ++ suitsKey "ak" w.ak ++ trumpKey "sideAk" w.sideAk ++
    (if w.longer.isEmpty then [] else [("longer", Json.arr (w.longer.map fun l =>
      Json.obj ([("longer", Json.str (suitLetter l.longer)), ("shorter", Json.str (suitLetter l.shorter))] ++
        if l.orEqual then [("orEqual", Json.bool true)] else [])))]) ++
    (if w.notes.isEmpty then [] else [("notes", Json.strs w.notes)]) ++
    (match h : w.anyOf with
      | none => []
      | some vs => [("anyOf", Json.arr (vs.attach.map fun ⟨v, hv⟩ =>
        have : sizeOf v < sizeOf w := anyOf_lt h hv
        v.toJson))]) ++
    (if w.allOf.isEmpty then [] else [("allOf", Json.arr (w.allOf.attach.map fun ⟨v, hv⟩ =>
      have : sizeOf v < sizeOf w := allOf_lt hv
      v.toJson))]))
termination_by w

/-- `w` with a range set by `set` if `free` says its key is free, else with
one more group of `allOf` that has only that range. -/
def When.put (w : When) (free : When → Bool) (set : When → When) : When :=
  if free w then set w else { w with allOf := w.allOf ++ [set {}] }

/-- `rs` with `r` for suit `s`. -/
def setSuit (rs : Suit → Option Range) (s : Suit) (r : Range) : Suit → Option Range :=
  fun s' => if s' = s then some r else rs s'

/-- `w` with one more atom. -/
def When.add (w : When) : Atom → When
  | (.metric .hcp, some r) => w.put (·.hcp.isNone) ({ · with hcp := some r })
  | (.metric .totalPoints, some r) => w.put (·.totalPoints.isNone) ({ · with totalPoints := some r })
  | (.metric (.supportPoints t), some r) => w.put (·.supportPoints.isNone) ({ · with supportPoints := some (t, r) })
  | (.metric .ruleOf20, some r) => w.put (·.ruleOf20.isNone) ({ · with ruleOf20 := some r })
  | (.metric (.length s), some r) => w.put (·.length s |>.isNone) fun w => { w with length := setSuit w.length s r }
  | (.metric .shortness, some r) => w.put (·.shortness.isNone) ({ · with shortness := some r })
  | (.metric .doubletons, some r) => w.put (·.doubletons.isNone) ({ · with doubletons := some r })
  | (.metric .aces, some r) => w.put (·.aces.isNone) ({ · with aces := some r })
  | (.metric .kings, some r) => w.put (·.kings.isNone) ({ · with kings := some r })
  | (.metric .queensJacks, some r) => w.put (·.qj.isNone) ({ · with qj := some r })
  | (.placed (.top s), some r) => w.put (·.top s |>.isNone) fun w => { w with top := setSuit w.top s r }
  | (.placed (.ak s), some r) => w.put (·.ak s |>.isNone) fun w => { w with ak := setSuit w.ak s r }
  | (.placed (.sideAk t), some r) => w.put (·.sideAk.isNone) ({ · with sideAk := some (t, r) })
  | (.longer l, _) => { w with longer := w.longer ++ [l] }
  | (.note n, _) => { w with notes := w.notes ++ [n] }
  | (_, none) => w

/-- A term's `when`: its atoms, the comparisons in the order of their text. -/
def termWhen (atoms : List Atom) : When :=
  let w := atoms.foldl When.add {}
  { w with longer := w.longer.mergeSort fun a b => decide (longerText a ≤ longerText b) }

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

/-- Is a lower bound `held` at least `bound`, if there is one? -/
def atLeast : Option Int → Option Int → Bool
  | _, none => true
  | some h, some b => h ≥ b
  | none, some _ => false

/-- Is an upper bound `held` at most `bound`, if there is one? -/
def atMost : Option Int → Option Int → Bool
  | _, none => true
  | some h, some b => h ≤ b
  | none, some _ => false

/-- Is every value in `held` in `bound`? -/
def tighter (held bound : Range) : Bool := atLeast held.min bound.min && atMost held.max bound.max

/-- Does a bound `held` on a quantity meet `bound` at least as tightly? A
quantity without a range meets any bound without one. -/
def fits : Option Range → Option Range → Bool
  | none, _ => true
  | some b, some h => tighter h b
  | some _, none => false

/-- Does every hand `narrow` admits meet `broad`: is each of `broad`'s bounds
one `narrow` meets at least as tightly? -/
def within (narrow broad : List Atom) : Bool :=
  broad.all fun x =>
    match narrow.lookup x.1 with
    | none => false
    | some held => fits x.2 held

/-- Does term `u` cover term `t`, each with its place: is every hand `t`
admits one `u` does, `u` strictly broader or the earlier? -/
def beats (u t : List Atom × Nat) : Bool :=
  u.2 != t.2 && within t.1 u.1 && (!within u.1 t.1 || u.2 < t.2)

/-- The terms less any a broader one admits. -/
def dropCovered (terms : List (List Atom)) : List (List Atom) :=
  let indexed := terms.zipIdx
  indexed.filterMap fun x => if indexed.any (beats · x) then none else some x.1

/-- Every way to take one of each list. -/
def combos {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | l :: ls => l.flatMap fun x => (combos ls).map (x :: ·)

/-- Does every way to take one case of each choice cover a term of `rest`:
are all of some term's atoms in the cases taken? -/
def factors (rest : List (List Atom)) (choices : List (List (List Atom))) : Bool :=
  (combos choices).all fun cs => rest.any fun t => t.all fun a => cs.any (·.contains a)

/-- The HCP no hand has: an unsatisfiable `when` asks for at least this. -/
def unsatisfiableHcp : Int := 99

/-- The `when` of a constraint. One with no term admits no hand, and asks for
more HCP than any hand has. -/
def whenOf (k : Constraint) : When :=
  match dropCovered (normalTerms k) with
  | [] => { hcp := some { min := some unsatisfiableHcp }, notes := ["unsatisfiable"] }
  | first :: more =>
    let terms := first :: more
    let shared := first.filter fun a => terms.all (·.contains a)
    let rest := dedupe (terms.map fun t => t.filter fun a => !shared.contains a)
    let w := termWhen shared
    if rest.length > 1 then
      let choices := (groups rest).map fun g => dedupe (rest.map (project · g))
      if factors rest choices then
        match choices with
        | [one] => { w with anyOf := some (one.map termWhen) }
        | _ => { w with allOf := w.allOf ++ choices.map fun cs => { anyOf := some (cs.map termWhen) } }
      else { w with anyOf := some (rest.map termWhen) }
    else w

/-- The `when` of a constraint as JSON. -/
def whenJson (k : Constraint) : Json := (whenOf k).toJson

end Bid.Build
