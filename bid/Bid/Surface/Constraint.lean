import Bid.Surface.Decl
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
        go (rest.dropWhile Char.isDigit) (.num (String.ofList d).toNat! :: acc) f
      else if c == '+' then go rest (.plus :: acc) f
      else if c == '-' then go rest (.dash :: acc) f
      else fail loc s!"unexpected character {pyQuote c.toString} in constraint"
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

/-- The parser's place in the tokens. -/
abbrev P := StateT (List Token) Parse

def peek : P (Option Token) := do return (← get).head?
def peek2 : P (Option Token) := do return (← get).drop 1 |>.head?
def take (loc : Loc) : P Token := do
  match ← get with
  | t :: rest => set rest; return t
  | [] => fail loc "constraint ended unexpectedly"
def eat (t : Token) : P Bool := do
  match ← get with
  | u :: rest => if u == t then set rest; return true else return false
  | [] => return false

def number (loc : Loc) : P Nat := do
  match ← take loc with
  | .num n => return n
  | t => fail loc s!"expected a number, got {pyQuote t.text}"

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
    | none => fail loc s!"{pyQuote w} is not a suit" hint
  | _ => fail loc s!"{pyQuote t.text} is not a suit" hint

/-- The trump a metric is counted in: `sp(H)`, or else the rule set's. -/
def trumpOf (env : Env) (word : String) (loc : Loc) : P Suit := do
  if ← eat (.op '(') then
    let t ← suit loc s!"write {word}(H)"
    if !(← eat (.op ')')) then fail loc s!"missing ')' after {word}("
    return t
  match env.trump with
  | some t => return t
  | none => fail loc s!"{word} needs a trump suit" s!"write {word}(H), or use it in a rule set that declares `trump`"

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
    let (base, end_) := match (String.ofList (word.toList.drop 5)).splitOn "-" with
      | [b] => (b, "")
      | [b, e] => (b, e)
      | _ => ("", "?")
    match base, reading end_ with
    | "hcp", some r => return .total (.hcp r) (← range loc)
    | "sp", some r =>
      match env.trump with
      | some t => return .total (.sp t r) (← range loc)
      | none => fail loc s!"{word} needs a trump suit" "use it in a rule set that declares `trump`"
    | _, _ => fail loc s!"unknown partnership total {pyQuote word}" "team-aces, team-kings, team-hcp, team-sp, with -max or -mid; or team <suit>"

mutual

partial def disjunction (env : Env) (loc : Loc) : P Needs := do
  let mut out ← conjunction env loc
  while ← eat (.op '|') do
    out := .or out (← conjunction env loc)
  return out

partial def conjunction (env : Env) (loc : Loc) : P Needs := do
  let mut out ← atom env loc
  while ← eat (.op ',') do
    out := .and out (← atom env loc)
  return out

partial def atom (env : Env) (loc : Loc) : P Needs := do
  if ← eat (.op '(') then
    let inner ← disjunction env loc
    if !(← eat (.op ')')) then fail loc "missing ')' in constraint"
    return inner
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
      | none, none => fail loc s!"unknown metric or shorthand {pyQuote word}" "metrics: hcp tp totalpoints sp supportpoints r20 ruleof20 short shortness doubletons aces kings top ak side-ak, team-…, suit letters C D H S; declare shorthands with `def`"
  | t => fail loc s!"expected a metric name, got {pyQuote t.text}"

/-- `H>S` compares two suits; `H>=5` bounds a length. -/
partial def lengthOrComparison (s : Suit) (loc : Loc) : P Needs := do
  match ← peek, ← peek2 with
  | some (.cmp op), some (.word _) =>
    let _ ← take loc
    let other ← suit loc "compare two suits (H>S) or bound a length (H>=5)"
    let (a, b) := if op == ">" || op == ">=" then (s, other) else (other, s)
    return .plain (.ofTerm { longer := [⟨a, b, op == ">=" || op == "<="⟩] })
  | _, _ => return bounding (.length s) (← range loc)

end

def parseNeeds (text : String) (env : Env) (loc : Loc) : Parse Needs := do
  let text := trim text
  if text.isEmpty then return .plain .any
  let toks ← tokenize text loc
  let (n, rest) ← (disjunction env loc).run toks
  match rest with
  | [] => return n
  | t :: _ => fail loc s!"trailing {pyQuote t.text} in constraint"

/-- Every `def`, read: each may use the ones before it in any order, so they
are read in passes until all are, or none more can be. -/
def resolveDefs (defs : List (String × String × Loc)) : Parse (List (String × Needs)) := do
  let mut out : List (String × Needs) := []
  let mut pending := defs
  while !pending.isEmpty do
    let mut left := []
    for (name, body, loc) in pending do
      match parseNeeds body { defs := out, totals := false } loc with
      | .ok n => out := out ++ [(name, n)]
      | .error _ => left := left ++ [(name, body, loc)]
    if left.length == pending.length then
      let (_, body, loc) := left.head!
      let _ ← parseNeeds body { defs := out, totals := false } loc
      return out
    pending := left
  return out

end Bid.Surface
