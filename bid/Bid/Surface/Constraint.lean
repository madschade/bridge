import Bid.Surface.Decl
import Bid.Surface.Eat
import Bid.Core.Rule

/-!
Reading a constraint, the text after a rule's call, into `Needs`:
`hcp 15-17, balanced | hcp 20-21`. `,` is AND, `|` is OR and binds loosest,
parentheses group. A metric is a word and a range (`hcp 13+`, `sp(H) 6-9`); a
suit's length is its letter and a range (`H 5+`); `H>S` compares two suits; a
`def` is used by name; a quoted string, or `note "…"`, is a note (`Term.notes`),
text for people that every hand holds. A partnership total (`team-hcp 25+`) is kept, to resolve
at a position.
-/

namespace Bid.Surface

inductive Token where
  | str (s : String)
  | op (c : Char)
  | cmp (s : String)
  | word (s : String)
  | num (n : Nat)
  | plus
  | dash
  deriving Repr, BEq, Inhabited

def Token.text : Token → String
  | .str s => s!"\"{s}\"" | .op c => c.toString | .cmp s => s | .word s => s
  | .num n => toString n | .plus => "+" | .dash => "-"

def isWordStart (c : Char) : Bool := c.isAlpha || c == '_'
def isWordChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '-'

/-- The number decimal digits write. -/
def digitsValue (ds : List Char) : Nat := ds.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0

def tokenize (text : String) (loc : Loc) : Parse (List Token) := do
  let rec go (cs : List Char) (acc : List Token) (fuel : Nat) : Parse (List Token) :=
    match fuel, cs with
    | 0, _ => pure acc.reverse
    | _, [] => pure acc.reverse
    | f + 1, c :: rest =>
      if c.isWhitespace then go rest acc f
      else if c == '"' then
        let body := rest.takeWhile (· != '"')
        go ((rest.dropWhile (· != '"')).drop 1) (.str (String.ofList body) :: acc) f
      else if c == '(' || c == ')' || c == ',' || c == '|' then go rest (.op c :: acc) f
      else if c == '>' || c == '<' then
        match rest with
        | '=' :: more => go more (.cmp (String.ofList [c, '=']) :: acc) f
        | _ => go rest (.cmp c.toString :: acc) f
      else if isWordStart c then
        let w := c :: rest.takeWhile isWordChar
        go (rest.dropWhile isWordChar) (.word (String.ofList w) :: acc) f
      else if c.isDigit then
        let d := c :: rest.takeWhile Char.isDigit
        go (rest.dropWhile Char.isDigit) (.num (digitsValue d) :: acc) f
      else if c == '+' then go rest (.plus :: acc) f
      else if c == '-' then go rest (.dash :: acc) f
      else fail loc s!"unexpected character {quoted c.toString} in constraint"
  go text.toList [] (text.length + 1)

/-- What a constraint is read against: the `def`s, the trump `sp` counts in,
and whether partnership totals are allowed (not in a `def` or a `domain`). -/
structure Env where
  defs : List (String × Needs) := []
  trump : Option Suit := none
  totals : Bool := true

def suitOf (s : String) : Option Suit :=
  match s.toUpper with
  | "C" => some .clubs | "D" => some .diamonds | "H" => some .hearts | "S" => some .spades
  | _ => none

/-- A metric a rule writes with one word and a range. -/
inductive Word where
  | plain (m : Metric)
  | suited (m : Suit → Metric)
  | trumped (m : Suit → Metric)
  | placed (p : Suit → Placed)
  | placedTrump (p : Suit → Placed)

def metricWord : String → Option Word
  | "hcp" => some (.plain .hcp)
  | "tp" | "totalpoints" => some (.plain .totalPoints)
  | "sp" | "supportpoints" => some (.trumped .supportPoints)
  | "r20" | "ruleof20" => some (.plain .ruleOf20)
  | "short" | "shortness" => some (.plain .shortness)
  | "doubletons" => some (.plain .doubletons)
  | "aces" => some (.plain .aces)
  | "kings" => some (.plain .kings)
  | "top" => some (.placed .top)
  | "ak" => some (.placed .ak)
  | "side-ak" => some (.placedTrump .sideAk)
  | _ => none

def bounding (m : Metric) (r : Range) : Needs := .plain (.ofTerm { bounds := [⟨m, r⟩] })

/-- A parser over a constraint's tokens. -/
abbrev P := Eat Token

def peek : P (Option Token) := Eat.peek
def peek2 : P (Option Token) := Eat.peek2
def take (loc : Loc) : P Token := Eat.take loc "constraint ended unexpectedly"
def eat (t : Token) : P Bool := Eat.eat t

def number (loc : Loc) : P Nat := do
  match ← take loc with
  | .num n => return n
  | t => fail loc s!"expected a number, got {quoted t.text}"

/-- `13+`, `13-15`, `<=10`, `>=13`, `<10`, `>12`, or `15`. -/
def range (loc : Loc) : P Range := do
  match ← peek with
  | some (.cmp op) =>
    let _ ← take loc
    let n : Int := ← number loc
    match op with
    | "<=" => return ⟨none, some n⟩
    | "<" => return ⟨none, some (n - 1)⟩
    | ">=" => return ⟨some n, none⟩
    | _ => return ⟨some (n + 1), none⟩
  | none => fail loc "expected a range"
  | _ =>
    let lo : Int := ← number loc
    if ← eat .plus then return ⟨some lo, none⟩
    if ← eat .dash then return ⟨some lo, some (← number loc)⟩
    return ⟨some lo, some lo⟩

def suit (loc : Loc) (hint : String) : P Suit := do
  let t ← take loc
  match t with
  | .word w => match suitOf w with
    | some s => return s
    | none => fail loc s!"{quoted w} is not a suit" hint
  | _ => fail loc s!"{quoted t.text} is not a suit" hint

/-- The trump a metric is counted in: `sp(H)`, or else the rule set's. -/
def trumpOf (env : Env) (word : String) (loc : Loc) : P Suit := do
  if ← eat (.op '(') then
    let t ← suit loc s!"write {word}(H)"
    if !(← eat (.op ')')) then fail loc s!"missing ')' after {word}("
    return t
  match env.trump with
  | some t => return t
  | none => fail loc s!"{word} needs a trump suit" s!"write {word}(H), or use it in a rule set that declares `trump`"

/-- The text before a word's one dash and after it (`hcp-max`: `hcp`, `max`);
the whole word and nothing where it has none; `("", "?")` where it has more. -/
def dashParts (cs : List Char) : String × String :=
  match cs.dropWhile (· != '-') with
  | [] => (String.ofList cs, "")
  | _ :: after =>
    if after.contains '-' then ("", "?") else (String.ofList (cs.takeWhile (· != '-')), String.ofList after)

def team (env : Env) (word : String) (loc : Loc) : P Needs := do
  if !env.totals then
    fail loc s!"{word} needs a position to read partner's hand from" "use it in a call rule, not in a `def` or a `domain`"
  match word with
  | "team-aces" => return .total .aces (← range loc)
  | "team-kings" => return .total .kings (← range loc)
  | "team" =>
    let s ← suit loc "write team S 9+"
    return .total (.length s) (← range loc)
  | _ =>
    let reading (end_ : String) : Option Reading :=
      match end_ with | "" => some .least | "max" => some .most | "mid" => some .middle | _ => none
    let (base, end_) := dashParts (word.toList.drop 5)
    match base, reading end_ with
    | "hcp", some r => return .total (.hcp r) (← range loc)
    | "sp", some r =>
      match env.trump with
      | some t => return .total (.sp t r) (← range loc)
      | none => fail loc s!"{word} needs a trump suit" "use it in a rule set that declares `trump`"
    | _, _ => fail loc s!"unknown partnership total {quoted word}" "team-aces, team-kings, team-hcp, team-sp, with -max or -mid; or team <suit>"

/-- `H>S` compares two suits; `H>=5` bounds a length. -/
def lengthOrComparison (s : Suit) (loc : Loc) : P Needs := do
  match ← peek, ← peek2 with
  | some (.cmp op), some (.word _) =>
    let _ ← take loc
    let other ← suit loc "compare two suits (H>S) or bound a length (H>=5)"
    let (a, b) := if op == ">" || op == ">=" then (s, other) else (other, s)
    return .plain (.ofTerm { longer := [⟨a, b, op == ">=" || op == "<="⟩] })
  | _, _ => return bounding (.length s) (← range loc)

/-- An atom other than a parenthesised constraint. -/
def word (env : Env) (loc : Loc) : P Needs := do
  match ← take loc with
  | .str s => return .plain (.ofTerm { notes := [s] })
  | .word word =>
    let low := word.toLower
    if low == "any" then return .plain .any
    if low == "never" then return .plain .never
    if low == "note" then
      match ← take loc with
      | .str s => return .plain (.ofTerm { notes := [s] })
      | _ => fail loc "note takes a quoted string: note \"...\""
    match metricWord low with
    | some (.plain m) => return bounding m (← range loc)
    | some (.suited m) => return bounding (m (← suit loc s!"write {low} S 2+")) (← range loc)
    | some (.trumped m) => return bounding (m (← trumpOf env low loc)) (← range loc)
    | some (.placed p) =>
      let m := p (← suit loc s!"write {low} S 2+")
      return .plain (.ofTerm { placed := [(m, ← range loc)] })
    | some (.placedTrump p) =>
      let m := p (← trumpOf env low loc)
      return .plain (.ofTerm { placed := [(m, ← range loc)] })
    | none =>
      if low.startsWith "team" then return ← team env low loc
      match suitOf word with
      | some s =>
        if word.length == 1 then return ← lengthOrComparison s loc
        else pure ()
      | none => pure ()
      match env.defs.lookup word, env.defs.lookup low with
      | some n, _ | none, some n => return n
      | none, none => fail loc s!"unknown metric or shorthand {quoted word}" "metrics: hcp tp totalpoints sp supportpoints r20 ruleof20 short shortness doubletons aces kings top ak side-ak, team-…, suit letters C D H S; declare shorthands with `def`"
  | t => fail loc s!"expected a metric name, got {quoted t.text}"

/-! Each parser below takes the tokens and is measured by `5 * tokens + rank`:
one that calls another on the same tokens has the higher rank, and every other
call is on fewer tokens. -/

mutual

/-- Constraints joined by `|`. -/
def disjunction (env : Env) (loc : Loc) (ts : List Token) : Parse (Needs × Rest ts) := do
  let (a, ⟨r, h⟩) ← conjunction env loc ts
  let (b, ⟨r', h'⟩) ← disjunctionMore env loc a r
  return (b, ⟨r', Nat.le_trans h' h⟩)
termination_by 5 * ts.length + 4

/-- `| c` as many times as written, each joined to `out`. -/
def disjunctionMore (env : Env) (loc : Loc) (out : Needs) (ts : List Token) : Parse (Needs × Rest ts) :=
  match ts with
  | .op '|' :: rest => do
    let (b, ⟨r, h⟩) ← conjunction env loc rest
    let (c, ⟨r', h'⟩) ← disjunctionMore env loc (.or out b) r
    return (c, ⟨r', by simp; omega⟩)
  | other => pure (out, ⟨other, Nat.le_refl _⟩)
termination_by 5 * ts.length + 3

/-- Atoms joined by `,`. -/
def conjunction (env : Env) (loc : Loc) (ts : List Token) : Parse (Needs × Rest ts) := do
  let (a, ⟨r, h⟩) ← atom env loc ts
  let (b, ⟨r', h'⟩) ← conjunctionMore env loc a r
  return (b, ⟨r', Nat.le_trans h' h⟩)
termination_by 5 * ts.length + 2

/-- `, a` as many times as written, each joined to `out`. -/
def conjunctionMore (env : Env) (loc : Loc) (out : Needs) (ts : List Token) : Parse (Needs × Rest ts) :=
  match ts with
  | .op ',' :: rest => do
    let (b, ⟨r, h⟩) ← atom env loc rest
    let (c, ⟨r', h'⟩) ← conjunctionMore env loc (.and out b) r
    return (c, ⟨r', by simp; omega⟩)
  | other => pure (out, ⟨other, Nat.le_refl _⟩)
termination_by 5 * ts.length + 1

/-- A parenthesised constraint, or a `word`. -/
def atom (env : Env) (loc : Loc) (ts : List Token) : Parse (Needs × Rest ts) :=
  match ts with
  | .op '(' :: rest => do
    let (inner, ⟨r, h⟩) ← disjunction env loc rest
    match r, h with
    | .op ')' :: r', h => return (inner, ⟨r', by simp at h ⊢; omega⟩)
    | _, _ => fail loc "missing ')' in constraint"
  | other => word env loc other
termination_by 5 * ts.length

end

def parseNeeds (text : String) (env : Env) (loc : Loc) : Parse Needs := do
  let text := trim text
  if text.isEmpty then return .plain .any
  let toks ← tokenize text loc
  let (n, ⟨rest, _⟩) ← disjunction env loc toks
  match rest with
  | [] => return n
  | t :: _ => fail loc s!"trailing {quoted t.text} in constraint"

/-- Every `def`, read: each may use the ones before it in any order, so they
are read in passes until all are, or none more can be. -/
def resolveDefs (defs : List (String × String × Loc)) : Parse (List (String × Needs)) :=
  go [] defs
where
  /-- One pass over `pending`, each read against `out` and those read before
  it; then the next pass over those left, while there are fewer left. -/
  go (out : List (String × Needs)) (pending : List (String × String × Loc)) : Parse (List (String × Needs)) :=
    if pending.isEmpty then return out
    else do
      let mut out := out
      let mut left := []
      for (name, body, loc) in pending do
        match parseNeeds body { defs := out, totals := false } loc with
        | .ok n => out := out ++ [(name, n)]
        | .error _ => left := left ++ [(name, body, loc)]
      if _h : left.length < pending.length then go out left
      else
        let (_, body, loc) := left.head!
        let _ ← parseNeeds body { defs := out, totals := false } loc
        return out
  termination_by pending.length

end Bid.Surface
