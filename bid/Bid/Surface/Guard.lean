import Bid.Surface.Constraint
import Bid.Spec.Language.Guard

/-!
Reading guards: an `on` set's situation and a rule's `if`, written as clauses
that name conditions (`responder, partner-opened 1-major as M, uncontested`).
Each clause is matched to a `condition` of the prelude or the system, its
slots filled in, and the condition's body read into a `SGuard`: a guard that
may still bind variables. `instantiate` turns it into a core `Guard` for one
value of each variable.

A condition's body joins clauses with `,` (and) and `|` (or), negates with
`not`, groups with parentheses, compares with `=`, `!=`, `<`, `<=`, `>`, `>=`,
tests membership with `in`, binds a strain with `as`, and reads the state's
fields with `.`: `opening.seat = partner, opening.bid in C, opening.bid.strain
as M`. A field alone holds when it is true, or has a value. A field followed by
a count (`me.calls 0`, `me.calls >=1`) compares it with the count. A clause that
names a condition (`not at-game`) is that condition's body.
-/

namespace Bid.Surface

/-- A value a guard reads, before its variables have values. -/
inductive SExpr where
  | core (e : Expr)
  | var (x : String)
  /-- The one of `pair` that no variable bound earlier holds. -/
  | other (pair : List Strain)
  deriving Repr, Inhabited

inductive SGuard where
  | yes
  | no
  | and (g h : SGuard)
  | or (g h : SGuard)
  | not (g : SGuard)
  | holds (e : SExpr)
  | cmp (op : Cmp) (a b : SExpr)
  | mem (e : SExpr) (among : Among)
  | bind (e : SExpr) (x : String)
  deriving Repr, Inhabited

/-- The variables a guard binds, in the order it binds them. -/
def SGuard.binds : SGuard → List String
  | .and g h | .or g h => (g.binds ++ h.binds).eraseDups
  | .not g => g.binds
  | .bind _ x => [x]
  | _ => []

/-- A guard's word tokens: words (with their dots), operators and numbers. -/
inductive GTok where
  | word (w : String)
  | op (s : String)
  | num (n : Nat)
  deriving Repr, BEq, Inhabited

def GTok.text : GTok → String
  | .word w => w | .op s => s | .num n => toString n

def isGuardWordChar (c : Char) : Bool := c.isAlphanum || c == '-' || c == '.' || c == '@' || c == '_'

def guardTokens (text : String) (loc : Loc) : Parse (List GTok) := do
  let rec go (cs : List Char) (acc : List GTok) (fuel : Nat) : Parse (List GTok) :=
    match fuel, cs with
    | 0, _ | _, [] => pure acc.reverse
    | f + 1, c :: rest =>
      if c.isWhitespace then go rest acc f
      else if c == ',' || c == '|' || c == '(' || c == ')' then go rest (.op c.toString :: acc) f
      else if c == '!' || c == '<' || c == '>' || c == '=' then
        match rest with
        | '=' :: more => go more (.op (String.ofList [c, '=']) :: acc) f
        | _ => if c == '!' then fail loc "`!` is written `!=`" else go rest (.op c.toString :: acc) f
      else if c.isDigit then
        let w := c :: rest.takeWhile isGuardWordChar
        let s := String.ofList w
        match natOf? s with
        | some n => go (rest.dropWhile isGuardWordChar) (.num n :: acc) f
        | none => go (rest.dropWhile isGuardWordChar) (.word s :: acc) f
      else if isGuardWordChar c then
        let w := c :: rest.takeWhile isGuardWordChar
        go (rest.dropWhile isGuardWordChar) (.word (String.ofList w) :: acc) f
      else fail loc s!"unexpected character '{c}' in a guard"
  go text.toList [] (text.length + 1)

def whoOf : String → Option Who
  | "me" => some .me | "partner" => some .partner | "lho" => some .lho | "rho" => some .rho
  | _ => none

def teamOf : String → Option Team
  | "us" => some .us | "them" => some .them
  | _ => none

def seatField : String → Option SeatField
  | "calls" => some .calls | "acted" => some .acted | "last-call" => some .lastCall
  | "last-bid" => some .lastBid | "since-opening" => some .sinceOpening
  | "since-partner-entered" => some .sincePartnerEntered | "competed" => some .competed
  | "partner-acted-since" => some .partnerActedSince | "partner-bid-since" => some .partnerBidSince
  | "partner-bid-since-call" => some .partnerBidSinceCall | "ran-from-double" => some .ranFromDouble
  | "range" => some .range
  | _ => none

def sideField : String → Option SideField
  | "fit" => some .fit | "suits" => some .suits | "force" => some .force | "asking" => some .asking
  | "last-bid" => some .lastBid | "first-actor" => some .firstActor | "acted" => some .acted
  | _ => none

def partOf : String → Option Part
  | "strain" => some .strain | "level" => some .level | "game-level" => some .gameLevel
  | "tag" => some .tag | "count" => some .count | "last" => some .last
  | _ => none

/-- The words a field begins with. -/
def fieldRoots : List String :=
  ["me", "partner", "lho", "rho", "us", "them", "opening", "standing", "trailing-passes", "depth", "flags"]

/-- A field, `partner.last-bid.strain`, from its dotted parts. -/
def fieldOf (parts : List String) (loc : Loc) : Parse Expr := do
  let (base, rest) ← match parts with
    | w :: f :: more =>
      match whoOf w, teamOf w with
      | some who, _ => match seatField f with
        | some sf => pure (Expr.field (.seat who sf), more)
        | none => fail loc s!"'{w}' has no field '{f}'"
      | _, some t => match sideField f with
        | some sf => pure (Expr.field (.side t sf), more)
        | none => fail loc s!"'{w}' has no field '{f}'"
      | none, none => match w, f with
        | "opening", "seat" => pure (.field .openingSeat, more)
        | "opening", "bid" => pure (.field .openingBid, more)
        | "standing", "seat" => pure (.field .standingSeat, more)
        | "standing", "bid" => pure (.field .standingBid, more)
        | "standing", "level" => pure (.field .standingLevel, more)
        | "standing", "doubled" => pure (.field .doubled, more)
        | _, _ => fail loc s!"no field '{w}.{f}'"
    | ["trailing-passes"] => pure (.field .trailingPasses, [])
    | ["depth"] => pure (.field .depth, [])
    | ["flags"] => pure (.field .flags, [])
    | [w] => match whoOf w with
      | some who => pure (.who who, [])
      | none => fail loc s!"'{w}' is not a field" "fields begin with me, partner, lho, rho, us, them, opening, standing, trailing-passes, depth or flags"
    | [] => fail loc "expected a field"
  rest.foldlM (init := base) fun e p => match partOf p with
    | some part => pure (.part e part)
    | none => fail loc s!"no part '{p}'" "parts: strain level game-level tag count last"

/-- A word written as a value: a strain, a call, a force, a doubling, a seat,
or else a name (a flag, a question asked). -/
def literalOf (w : String) : Value :=
  match w with
  | "C" | "c" => .strain (.suit .clubs) | "D" | "d" => .strain (.suit .diamonds)
  | "H" | "h" => .strain (.suit .hearts) | "S" | "s" => .strain (.suit .spades)
  | "N" | "NT" => .strain .notrump
  | "X" => .call .double | "XX" => .call .redouble | "pass" => .call .pass
  | "none" => .force .none | "invitational" => .force .invitational | "forcing" => .force .forcing
  | "game-forcing" => .force .gameForcing | "signoff" => .force .signoff
  | "undoubled" => .doubled .undoubled | "doubled" => .doubled .doubled
  | "redoubled" => .doubled .redoubled
  | _ => .name w

/-- A class of the program, by name: its levels and strains. -/
def classOf (classes : List (String × CallClass)) (w : String) : Option CallClass :=
  if w == "any" then some .any else classes.lookup w

/-- `level 1, strain H S`: a class's body. -/
def parseClassBody (body : String) (loc : Loc) : Parse CallClass := do
  let mut levels : List Nat := []
  let mut strains : List Strain := []
  for part in (splitAt ',' body).map trim do
    match words part with
    | "level" :: ns => levels := levels ++ ns.filterMap natOf?
    | "strain" :: ss =>
      for x in ss do
        match literalOf x with
        | .strain t => strains := strains ++ [t]
        | _ => fail loc s!"'{x}' is not a strain"
    | [] => pure ()
    | w :: _ => fail loc s!"a class is written with `level` and `strain`, not '{w}'"
  return .bids levels strains

/-- What a guard is read against: the program's conditions and classes. -/
structure GEnv where
  conditions : List Condition
  classes : List (String × CallClass)
  /-- How deep conditions have referred to one another, to stop a cycle. -/
  depth : Nat := 0

/-- Is `w` a slot in a condition's header: a single capital letter? -/
def isSlot (w : String) : Bool := w.length == 1 && (w.toList.headD ' ').isUpper

/-- The condition `clause` names, and its slots' words, if it names one. -/
def matchCondition (conds : List Condition) (clause : List String) :
    Option (Condition × List (String × String)) :=
  conds.findSome? fun c =>
    if c.header.length != clause.length then none
    else
      let pairs := c.header.zip clause
      if pairs.all (fun (h, w) => isSlot h || h == w) then
        some (c, pairs.filter (isSlot ·.1))
      else none

/-- A parser over a guard's tokens. -/
abbrev GP := Eat GTok

def gpeek : GP (Option GTok) := Eat.peek
def gtake (loc : Loc) : GP GTok := Eat.take loc "guard ended unexpectedly"
def geat (t : GTok) : GP Bool := Eat.eat t

def cmpOf : String → Option Cmp
  | "=" | "==" => some .eq | "!=" => some .ne | "<" => some .lt | "<=" => some .le
  | ">" => some .gt | ">=" => some .ge
  | _ => none

/-- The words up to the next `,`, `|` or `)`, and the tokens after them. -/
def clauseWords : (ts : List GTok) → List String × Rest ts
  | .word w :: rest => let (ws, ⟨r, h⟩) := clauseWords rest; (w :: ws, ⟨r, by simp; omega⟩)
  | .num n :: rest => let (ws, ⟨r, h⟩) := clauseWords rest; (toString n :: ws, ⟨r, by simp; omega⟩)
  | .op o :: rest =>
    if o == "," || o == "|" || o == ")" then ([], ⟨.op o :: rest, Nat.le_refl _⟩)
    else let (ws, ⟨r, h⟩) := clauseWords rest; (o :: ws, ⟨r, by simp; omega⟩)
  | [] => ([], ⟨[], Nat.le_refl _⟩)

/-- A value: a field, `other <class>`, or a literal word or number. -/
def gExpr (env : GEnv) (loc : Loc) : GP SExpr := do
  match ← gtake loc with
  | .num n => return .core (.lit (.nat n))
  | .word "other" =>
    match ← gtake loc with
    | .word w => match classOf env.classes w with
      | some (.bids _ strains) => return .other strains
      | _ => fail loc s!"`other` takes a class of strains, not '{w}'"
    | t => fail loc s!"`other` takes a class, not '{t.text}'"
  | .word w =>
    let parts := splitAt '.' w
    if fieldRoots.contains parts.head! then return .core (← liftM (fieldOf parts loc))
    if isSlot w && w != "C" && w != "D" && w != "H" && w != "S" && w != "N" && w != "X" then
      return .var w
    return .core (.lit (literalOf w))
  | t => fail loc s!"expected a value, got '{t.text}'"

/-- A clause that names no condition: a value, alone or compared, or `in` a
class, or bound `as` a name. -/
def gValue (env : GEnv) (loc : Loc) : GP SGuard := do
  let e ← gExpr env loc
  match ← gpeek with
  | some (.op o) =>
    match cmpOf o with
    | some op => let _ ← gtake loc; return .cmp op e (← gExpr env loc)
    | none => return .holds e
  | some (.num n) => let _ ← gtake loc; return .cmp .eq e (.core (.lit (.nat n)))
  | some (.word "in") =>
    let _ ← gtake loc
    match ← gtake loc with
    | .word w =>
      if w.startsWith "@" then return .mem e (.tag (String.ofList (w.toList.drop 1)))
      match teamOf w with
      | some t => return .mem e (.team t)
      | none => match classOf env.classes w with
        | some c => return .mem e (.cls c)
        | none =>
          let parts := splitAt '.' w
          if fieldRoots.contains parts.head! then return .mem e (.expr (← liftM (fieldOf parts loc)))
          let names := (("any" :: env.classes.map (·.1)).toArray.qsort (· < ·)).toList.eraseDups
          fail loc s!"unknown call class {quoted w}" s!"one of: {", ".intercalate names}, or a rule's tag: @weak-two"
    | t => fail loc s!"`in` takes a class, a tag, a side or a field, not '{t.text}'"
  | some (.word "as") =>
    let _ ← gtake loc
    match ← gtake loc with
    | .word x => return .bind e x
    | t => fail loc s!"`as` takes a variable, not '{t.text}'"
  | _ => return .holds e

/-! Each parser below is measured by how deep in conditions it is (`17 -
depth`; a condition deeper than 16 is an error), then by `8 * tokens + rank`:
one that calls another on the same tokens has the higher rank, and every other
call is on fewer tokens. A condition's body is parsed one level deeper. -/

mutual

/-- Guards joined by `|`. -/
def gDisj (env : GEnv) (loc : Loc) (ts : List GTok) : Parse (SGuard × Rest ts) := do
  let (a, ⟨r, h⟩) ← gConj env loc ts
  let (b, ⟨r', h'⟩) ← gDisjMore env loc a r
  return (b, ⟨r', Nat.le_trans h' h⟩)
termination_by (17 - env.depth, 8 * ts.length + 6)

/-- `| g` as many times as written, each joined to `out`. -/
def gDisjMore (env : GEnv) (loc : Loc) (out : SGuard) (ts : List GTok) : Parse (SGuard × Rest ts) :=
  match ts with
  | .op "|" :: rest => do
    let (b, ⟨r, h⟩) ← gConj env loc rest
    let (c, ⟨r', h'⟩) ← gDisjMore env loc (.or out b) r
    return (c, ⟨r', by simp; omega⟩)
  | other => pure (out, ⟨other, Nat.le_refl _⟩)
termination_by (17 - env.depth, 8 * ts.length + 5)

/-- Guards joined by `,`. -/
def gConj (env : GEnv) (loc : Loc) (ts : List GTok) : Parse (SGuard × Rest ts) := do
  let (a, ⟨r, h⟩) ← gUnary env loc ts
  let (b, ⟨r', h'⟩) ← gConjMore env loc a r
  return (b, ⟨r', Nat.le_trans h' h⟩)
termination_by (17 - env.depth, 8 * ts.length + 4)

/-- `, g` as many times as written, each joined to `out`. -/
def gConjMore (env : GEnv) (loc : Loc) (out : SGuard) (ts : List GTok) : Parse (SGuard × Rest ts) :=
  match ts with
  | .op "," :: rest => do
    let (b, ⟨r, h⟩) ← gUnary env loc rest
    let (c, ⟨r', h'⟩) ← gConjMore env loc (.and out b) r
    return (c, ⟨r', by simp; omega⟩)
  | other => pure (out, ⟨other, Nat.le_refl _⟩)
termination_by (17 - env.depth, 8 * ts.length + 3)

/-- `not g`, a parenthesised guard, or an atom. -/
def gUnary (env : GEnv) (loc : Loc) (ts : List GTok) : Parse (SGuard × Rest ts) :=
  match ts with
  | .word "not" :: rest => do
    let (g, ⟨r, h⟩) ← gUnary env loc rest
    return (.not g, ⟨r, by simp; omega⟩)
  | .op "(" :: rest => do
    let (g, ⟨r, h⟩) ← gDisj env loc rest
    match r, h with
    | .op ")" :: r', h => return (g, ⟨r', by simp at h ⊢; omega⟩)
    | _, _ => fail loc "missing ')' in guard"
  | other => gAtom env loc other
termination_by (17 - env.depth, 8 * ts.length + 2)

/-- A clause naming a condition, standing for that condition's body; else a
`gValue`. -/
def gAtom (env : GEnv) (loc : Loc) (ts : List GTok) : Parse (SGuard × Rest ts) :=
  match ts with
  | .word w :: rest =>
    let root := (splitAt '.' w).head!
    if !fieldRoots.contains root && w != "other" && !isSlot w then
      let (ws, after) := clauseWords (.word w :: rest)
      match matchCondition env.conditions ws with
      | some (c, slots) => do return (← expandCondition env c slots loc, after)
      | none => gValue env loc (.word w :: rest)
    else gValue env loc (.word w :: rest)
  | other => gValue env loc other
termination_by (17 - env.depth, 8 * ts.length + 1)

/-- The guard a condition is, with its slots filled in: each slot word in its
body replaced by the clause's word. -/
def expandCondition (env : GEnv) (c : Condition) (slots : List (String × String)) (loc : Loc) :
    Parse SGuard :=
  if _h : env.depth > 16 then fail loc s!"condition '{" ".intercalate c.header}' refers to itself"
  else do
    if (trim c.body).isEmpty then return .yes
    let toks ← guardTokens c.body c.loc
    let mut filled : List GTok := []
    for t in toks do
      match t with
      | .word w => match slots.lookup w with
        | some v => filled := filled ++ (← guardTokens v loc)
        | none => filled := filled ++ [t]
      | _ => filled := filled ++ [t]
    let (g, ⟨rest, _⟩) ← gDisj { env with depth := env.depth + 1 } c.loc filled
    match rest with
    | [] => return g
    | t :: _ => fail c.loc s!"trailing '{t.text}' in condition '{" ".intercalate c.header}'"
termination_by (17 - env.depth, 0)

end

/-- The conditions a guard can name, sorted: each declared condition's first
word, and `not`. -/
def vocabulary (env : GEnv) : List String :=
  (("not" :: env.conditions.filterMap (·.header.head?)).toArray.qsort (· < ·)).toList.eraseDups

/-- A guard as an `on` set (`rule` false) or an `if` (`rule` true) writes it:
comma-separated clauses, each a condition, optionally after `not`, or a
comparison of two words (`S != H`, `H > D`, by suit rank). A problem inside a
condition's body is reported where the clause names it. -/
def parseClauses (env : GEnv) (text : String) (loc : Loc) (rule : Bool := false) : Parse SGuard := do
  let clauses := ((splitAt ',' text).map trim).filter (· ≠ "")
  clauses.foldlM (init := SGuard.yes) fun acc clause => do
    let (negated, ws) := match words clause with
      | "not" :: more => (true, more)
      | ws => (false, ws)
    let g ← match ws with
      | [a, op, b] =>
        match cmpOf op with
        | some o => pure (SGuard.cmp o (.core (.lit (literalOf a))) (.core (.lit (literalOf b))))
        | none => clauseGuard env ws clause loc
      | _ => clauseGuard env ws clause loc
    if rule then
      if !g.binds.isEmpty then
        fail loc s!"`if {" ".intercalate ws}`: an `if` cannot bind a name" "bind it in the situation's `on`"
    let g := if negated then .not g else g
    pure (if acc matches .yes then g else .and acc g)
where
  clauseGuard (env : GEnv) (ws : List String) (clause : String) (loc : Loc) : Parse SGuard :=
    match matchCondition env.conditions ws with
    | some (c, slots) => match expandCondition env c slots loc with
      | .ok g => .ok g
      | .error e => .error { e with loc := some loc }
    | none =>
      if rule then
        fail loc s!"unknown `if` condition {quoted (" ".intercalate ws)}"
          s!"known conditions: {", ".intercalate (vocabulary env)}, or the forms A == B, A != B and, comparing suit rank, A < B / A > B / A <= B / A >= B"
      else fail loc s!"unknown situation condition {quoted clause}" s!"known conditions: {", ".intercalate (vocabulary env)}"

/-- A guard's clause count: where two situations hold, the one with more
clauses applies. -/
def specificity (text : String) : Nat := (((splitAt ',' text).map trim).filter (· ≠ "")).length

/-- The core guard `g` is when each variable takes its value in `σ`. A binding
becomes a comparison with the variable's value; `other` is the one of its pair
no variable bound earlier holds, and fails unless exactly one is. -/
def SGuard.instantiate (σ : List (String × Strain)) : SGuard → List String → Guard × List String
  | .yes, b => (.yes, b)
  | .no, b => (.not .yes, b)
  | .and g h, b =>
    let (g', b) := g.instantiate σ b
    let (h', b) := h.instantiate σ b
    (.and g' h', b)
  | .or g h, b =>
    let (g', b1) := g.instantiate σ b
    let (h', b2) := h.instantiate σ b
    (.or g' h', (b1 ++ b2).eraseDups)
  | .not g, b => (.not (g.instantiate σ b).1, b)
  | .holds e, b => match value σ b e with
    | some e => (.holds e, b)
    | none => (.not .yes, b)
  | .cmp op x y, b => match value σ b x, value σ b y with
    | some x, some y => (.cmp op x y, b)
    | _, _ => (.not .yes, b)
  | .mem e among, b => match value σ b e with
    | some e => (.mem e among, b)
    | none => (.not .yes, b)
  | .bind e x, b => match value σ b e, σ.lookup x with
    | some e, some t => (.cmp .eq e (.lit (.strain t)), b ++ [x])
    | _, _ => (.not .yes, b ++ [x])
where
  /-- A value once the variables have theirs; none when `other` finds no one
  strain. -/
  value (σ : List (String × Strain)) (bound : List String) : SExpr → Option Expr
    | .core e => some e
    | .var x => (σ.lookup x).map fun t => .lit (.strain t)
    | .other pair =>
      let taken := pair.filter fun t => bound.any fun v => σ.lookup v == some t
      match taken, pair.filter (!taken.contains ·) with
      | [_], [t] => some (.lit (.strain t))
      | _, _ => none

end Bid.Surface

namespace Bid.Surface

/-- A rule's call, as written once its placeholders are filled in: `2NT`, `3H`,
`pass`, `X`, `XX`, or `^S`, the cheapest spade bid above the standing bid
(`^^S` the one a level higher). -/
def parseCallPattern (text : String) (loc : Loc) : Parse CallPattern := do
  let t := trim text
  match t.toLower with
  | "pass" | "p" => return .fixed .pass
  | "x" | "double" => return .fixed .double
  | "xx" | "redouble" => return .fixed .redouble
  | _ => pure ()
  if t.contains '{' then fail loc s!"unbound parameter in call pattern {quoted t}" "every {name} must be supplied by the block's arguments"
  let strainOf (s : String) : Option Strain :=
    match (replaceStr s.toUpper "NT" "N") with
    | "C" => some (.suit .clubs) | "D" => some (.suit .diamonds) | "H" => some (.suit .hearts)
    | "S" => some (.suit .spades) | "N" => some .notrump
    | _ => none
  if t.startsWith "^" then
    let carets := (t.toList.takeWhile (· == '^')).length
    match strainOf (trim (String.ofList (t.toList.drop carets))) with
    | some s => return .cheapest s (carets - 1)
    | none => fail loc s!"not a strain in call pattern {quoted t}" "write ^ followed by one of: C, D, H, S, N"
  match t.toList with
  | d :: rest =>
    match natOf? d.toString, strainOf (String.ofList rest) with
    | some l, some s =>
      if h : 1 ≤ l ∧ l ≤ maxLevel then return .fixed (.bid ⟨l, s, h⟩)
      else fail loc s!"not a call pattern: {quoted t}"
    | _, _ => fail loc s!"not a call pattern: {quoted t}" "write a level and strain (2H, 3NT), or pass / X / XX"
  | [] => fail loc "a rule needs a call"

end Bid.Surface
