import Bid.Surface.Lines

/-!
A system as written: its declarations, with constraints, guards and prose
still text. `Decl.lean` reads lines into a `Program`; `Load.lean` reads a
system's files and the system it extends.
-/

namespace Bid.Surface

/-- A block or ladder named with its arguments: `raise(T=H)`, `weak-two(S)`. -/
structure Invocation where
  name : String
  named : List (String × String) := []
  positional : List String := []
  deriving Repr, Inhabited

/-- One call and what the system says about it, as written. -/
structure CallRule where
  pattern : String
  needs : String
  loc : Loc
  shows : List String := []
  denies : List String := []
  why : String := ""
  instruction : String := ""
  alias : String := ""
  tag : String := ""
  priority : String := ""
  guard : String := ""
  /-- The `forcing` word, if the rule has one. -/
  force : Option String := none
  asking : String := ""
  agree : String := ""
  sets : List String := []
  isElse : Bool := false
  deriving Repr, Inhabited

inductive Item where
  | rule (r : CallRule)
  | use (inv : Invocation) (loc : Loc)
  deriving Repr, Inhabited

inductive SetKind where
  | block | ladder | root | on
  deriving Repr, Inhabited, BEq

structure RuleSet where
  name : String
  params : List String := []
  items : List Item := []
  loc : Loc
  kind : SetKind
  cover : Bool := false
  fallback : Bool := false
  isPartial : Bool := false
  domain : String := ""
  trump : String := ""
  guard : String := ""
  deriving Repr, Inhabited

/-- A `condition`: its header's words, with slots in capitals (`partner-opened
C as M`), and its body, as written. -/
structure Condition where
  header : List String
  body : String
  loc : Loc
  deriving Repr, Inhabited

/-- A `class`: a kind of bid, by name, and its body (`level 1, strain H S`). -/
structure ClassDecl where
  name : String
  body : String
  loc : Loc
  deriving Repr, Inhabited

structure Program where
  systemId : String := ""
  name : String := ""
  summary : String := ""
  maxDepth : Nat := 24
  defs : List (String × String × Loc) := []
  consts : List (String × Nat × Loc) := []
  blocks : List (String × RuleSet) := []
  root : Option RuleSet := none
  situations : List RuleSet := []
  conditions : List Condition := []
  classes : List ClassDecl := []
  deriving Repr, Inhabited

/-- A problem in a system's text, and where. -/
structure SourceError where
  loc : Option Loc
  message : String
  hint : String := ""
  deriving Repr

instance : ToString SourceError where
  toString e :=
    let at_ := match e.loc with | some l => s!"{l}: " | none => ""
    let hint := if e.hint.isEmpty then "" else s!"\n  hint: {e.hint}"
    s!"{at_}error: {e.message}{hint}"

/-- A name or text in quotes, as a message prints it: in single quotes, or in
double quotes when it holds a single quote and no double one, with a
backslash before a backslash or the quote. -/
def quoted (s : String) : String :=
  let q := if s.contains '\'' && !s.contains '"' then '"' else '\''
  let body := s.toList.flatMap fun c =>
    if c == '\\' then ['\\', '\\'] else if c == q then ['\\', c] else [c]
  String.ofList (q :: body ++ [q])

/-- The longest block `a[i:i+k] = b[j:j+k]` within `a[alo:ahi]` and
`b[blo:bhi]`: the earliest in `a`, then in `b`, among the longest. -/
def longestMatch (a b : Array Char) (alo ahi blo bhi : Nat) : Nat × Nat × Nat := Id.run do
  let mut best := (alo, blo, 0)
  -- How long a match ends at each place in `b`, for the place in `a` before.
  let mut ending : Array Nat := Array.replicate (b.size + 1) 0
  for i in [alo:ahi] do
    let mut next : Array Nat := Array.replicate (b.size + 1) 0
    for j in [blo:bhi] do
      if a[i]! == b[j]! then
        let k := (if j > blo then ending[j]! else 0) + 1
        next := next.set! (j + 1) k
        if k > best.2.2 then best := (i + 1 - k, j + 1 - k, k)
    ending := next
  return best

/-- How many characters `a[alo:ahi]` and `b[blo:bhi]` share in matching
blocks: the longest block, then those to its left and to its right. -/
def matched (a b : Array Char) (alo ahi blo bhi : Nat) : Nat :=
  let (i, j, k) := longestMatch a b alo ahi blo bhi
  if _hk : k = 0 then 0
  else if _h : alo ≤ i ∧ i + k ≤ ahi ∧ blo ≤ j ∧ j + k ≤ bhi then
    k + matched a b alo i blo j + matched a b (i + k) ahi (j + k) bhi
  else k
termination_by ahi - alo
decreasing_by all_goals omega

/-- How alike two strings are, as Python's `difflib.SequenceMatcher.ratio`
says: twice the characters in matching blocks over both lengths. -/
def likeness (a b : String) : Float :=
  let (x, y) := (a.toList.toArray, b.toList.toArray)
  if x.size + y.size == 0 then 1.0
  else 2.0 * (matched x y 0 x.size 0 y.size).toFloat / (x.size + y.size).toFloat

/-- The candidate most like `word`, if one is at least 0.6 alike; the greatest
of those equally alike: Python's `difflib.get_close_matches(word, cs, n=1)`. -/
def closeMatch (word : String) (cs : List String) : Option String :=
  let pick (best : Option (Float × String)) (c : String) : Option (Float × String) :=
    let r := likeness c word
    if r < 0.6 then best
    else match best with
      | some (r', c') => if r > r' || (r == r' && c > c') then some (r, c) else some (r', c')
      | none => some (r, c)
  (cs.foldl pick none).map (·.2)

abbrev Parse := Except SourceError

def fail {α : Type} (loc : Loc) (message : String) (hint : String := "") : Parse α :=
  throw ⟨some loc, message, hint⟩

end Bid.Surface
