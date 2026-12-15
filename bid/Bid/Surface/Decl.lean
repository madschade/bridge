import Bid.Surface.Syntax

/-!
Reading a system's lines into a `Program`. Every declaration first, then every
`replace` and `remove`, then every `extend`, so each finds what it changes
whichever file declares it.

A call rule is its call, then its constraint up to the first attribute word,
then attributes, inline or on the lines beneath it:

```
1NT  hcp 15-17, balanced   priority 2
  shows 15-17 HCP; balanced
```
-/

namespace Bid.Surface

/-- Every attribute word a call rule can carry, and whether its value is prose:
the rest of the line. `where` and `when` are other words for `if`. -/
def attributeWords : List (String × Bool) :=
  [("shows", true), ("denies", true), ("why", true), ("instruction", true),
   ("alias", false), ("if", false), ("where", false), ("when", false), ("priority", false),
   ("forcing", false), ("asking", false), ("agree", false), ("sets", false), ("else", false),
   ("use", false)]

def isProse (word : String) : Bool := (attributeWords.lookup word).getD false

/-- The force words a `forcing` line may use. -/
def forceWords : List String :=
  ["none", "invitational", "invite", "forcing", "game-forcing", "gf", "signoff", "asking"]

/-- Where the earliest attribute word starts in `text`, and which, matched as a
whole word. -/
def nextKeyword (text : String) : Option (Nat × String) :=
  let padded := " " ++ text ++ " "
  attributeWords.foldl (init := none) fun best (k, _) =>
    let pieces := splitOnStr padded (" " ++ k ++ " ")
    match pieces with
    | first :: _ :: _ =>
      let i := first.length
      match best with
      | some (j, _) => if i < j then some (i, k) else best
      | none => some (i, k)
    | _ => best

/-- `<constraint> [word value]…` split into the constraint and the attributes. -/
def splitInline (text : String) : String × List (String × String) :=
  match nextKeyword text with
  | none => (text, [])
  | some (cut, kw) =>
    let constraint := trim (String.ofList (text.toList.take cut))
    let rec go (kw : String) (buf : String) (acc : List (String × String)) :
        List (String × String) :=
      if isProse kw || buf.isEmpty then acc ++ [(kw, trim buf)]
      else match nextKeyword buf with
        | none => acc ++ [(kw, trim buf)]
        | some (c, nxt) =>
          go nxt (String.ofList (buf.toList.drop (c + nxt.length + 1))) (acc ++ [(kw, trim (String.ofList (buf.toList.take c)))])
    termination_by buf.length
    decreasing_by
      simp only [Bool.or_eq_true, not_or, String.isEmpty_iff] at *
      have : buf.length ≠ 0 := fun h => by simp_all [String.length_eq_zero_iff]
      simp only [String.length_ofList, List.length_drop, String.length_toList]
      omega
    (constraint, go kw (String.ofList (text.toList.drop (cut + kw.length + 1))) [])

/-- `a; b`: several things shown, or denied, on one line. -/
def phrases (value : String) : List String := ((splitAt ';' value).map trim).filter (· ≠ "")

def applyAttribute (r : CallRule) (word value : String) (loc : Loc) : Parse CallRule :=
  match word with
  | "shows" => pure { r with shows := r.shows ++ phrases value }
  | "denies" => pure { r with denies := r.denies ++ phrases value }
  | "why" => pure { r with why := trim (r.why ++ " " ++ value) }
  | "instruction" => pure { r with instruction := value }
  | "alias" => pure { r with alias := value }
  | "if" | "where" | "when" => pure { r with guard := value }
  | "priority" => pure { r with priority := trim value }
  | "forcing" =>
    let key := (if (trim value).isEmpty then "forcing" else trim value).toLower
    if forceWords.contains key then pure { r with force := some key }
    else fail loc s!"unknown forcing level '{value}'" s!"one of: {", ".intercalate forceWords}"
  | "asking" => pure { r with asking := value, force := some "asking" }
  | "agree" => pure { r with agree := trim value }
  | "sets" => pure { r with sets := r.sets ++ (words value).filter (!r.sets.contains ·) }
  | "else" =>
    if (trim value).isEmpty then pure { r with isElse := true }
    else fail loc "`else` takes no value"
  | "use" => fail loc "`use` goes on a line of its own in the rule set"
  | _ => fail loc s!"unknown attribute '{word}'"
      s!"attributes: {" ".intercalate (attributeWords.map (·.1))}"

def parseCallRule (n : Node) : Parse CallRule := do
  let (pattern, tail) := match splitAt ' ' n.text with
    | p :: more => (p, trim (" ".intercalate more))
    | [] => ("", "")
  let ws := words tail
  let (tag, tail) := match ws.getLast? with
    | some w => if w.startsWith "@" then (String.ofList (w.toList.drop 1), " ".intercalate ws.dropLast)
      else ("", tail)
    | none => ("", tail)
  let (constraint, inline) := splitInline tail
  let constraint := trim (String.ofList ((trim constraint).toList.reverse.dropWhile (· == ',')).reverse)
  let mut r : CallRule := { pattern, needs := constraint, loc := n.loc, tag }
  for (kw, v) in inline do
    r ← applyAttribute r kw v n.loc
  for c in n.children do
    let (leading, attrs) := splitInline c.text
    if attrs.isEmpty then
      r ← applyAttribute r c.head c.rest c.loc
    else if !(trim leading).isEmpty then
      fail c.loc s!"unexpected '{trim leading}' before '{attrs.head!.1}'" "an attribute line starts with the attribute name"
    else
      for (kw, v) in attrs do
        r ← applyAttribute r kw v c.loc
  return r

/-- `major-raise(M, step)`: the name, and the parameters. -/
def parseSignature (text : String) (loc : Loc) : Parse (String × List String) := do
  let text := trim text
  match splitAt '(' text with
  | [name] => pure (name, [])
  | name :: tail =>
    let inner := "(".intercalate tail
    if !inner.endsWith ")" then fail loc s!"missing ')' in signature '{text}'"
    else
      let inner := String.ofList (inner.toList.dropLast)
      pure (trim name, ((splitAt ',' inner).map trim).filter (· ≠ ""))
  | [] => pure ("", [])

/-- `raise-structure(H, step=2)`: positional arguments first, then named. -/
def parseInvocation (text : String) (loc : Loc) : Parse Invocation := do
  let (name, given) ← parseSignature text loc
  let mut named : List (String × String) := []
  let mut positional : List String := []
  for g in given do
    match splitAt '=' g with
    | k :: v :: more => named := named ++ [(trim k, trim ("=".intercalate (v :: more)))]
    | _ =>
      if !named.isEmpty then
        fail loc s!"positional argument '{g}' after a named one"
      positional := positional ++ [trim g]
  return { name, named, positional }

/-- What the lines of a rule set say: its rules, and the settings among them. -/
structure Body where
  items : List Item := []
  cover : Bool := false
  fallback : Bool := false
  isPartial : Bool := false
  domain : String := ""
  trump : String := ""

def parseBody (nodes : List Node) : Parse Body :=
  nodes.foldlM (init := {}) fun b n =>
    match n.head with
    | "cover" => pure { b with cover := true }
    | "fallback" => pure { b with fallback := true }
    | "partial" => pure { b with isPartial := true }
    | "domain" => pure { b with domain := n.rest }
    | "trump" => pure { b with trump := n.rest }
    | "use" =>
      if n.children.isEmpty then do
        let inv ← parseInvocation n.rest n.loc
        pure { b with items := b.items ++ [.use inv n.loc] }
      else do
        let r ← parseCallRule n
        pure { b with items := b.items ++ [.rule r] }
    | _ => do
      let r ← parseCallRule n
      pure { b with items := b.items ++ [.rule r] }

/-- A guard as a key: its clauses, each trimmed, joined by `, `. -/
def guardKey (guard : String) : String := ", ".intercalate ((splitAt ',' guard).map trim)

/-- Every node beneath, depth first. -/
def flatten (nodes : List Node) : List Node :=
  nodes.flatMap fun n => n :: flatten n.children
termination_by sizeOf nodes
decreasing_by
  have hn := List.sizeOf_lt_of_mem ‹n ∈ nodes›
  rcases n with ⟨_, _, _, children⟩
  simp only [Node.mk.sizeOf_spec] at hn ⊢
  show sizeOf children < sizeOf nodes
  omega

def isLowerName (s : String) : Bool :=
  match s.toList with
  | c :: cs => c.isLower && cs.all fun d => d.isLower || d.isDigit || d == '-'
  | [] => false

/-- A `condition` or `class` line's header and body: the header is the words
up to the first run of two or more spaces; the body is the rest of the line,
or else the lines indented beneath. -/
def splitHeader (n : Node) : List String × String :=
  let rest := n.rest
  let (header, body) := match splitOnStr rest "  " with
    | h :: more => (words h, trim ("  ".intercalate more))
    | [] => ([], "")
  let body := if body.isEmpty then " ".intercalate ((flatten n.children).map (·.text)) else body
  (header, body)

def parseDecl (p : Program) (n : Node) : Parse Program := do
  match n.head with
  | "system" =>
    let mut p := { p with systemId := if n.rest.isEmpty then p.systemId else n.rest }
    for c in n.children do
      match c.head with
      | "name" => p := { p with name := c.rest }
      | "summary" => p := { p with summary := c.rest }
      | "extends" => pure ()
      | "max-depth" =>
        match natOf? c.rest with
        | some d => p := { p with maxDepth := d }
        | none => fail c.loc s!"max-depth is a number of calls, given '{c.rest}'"
      | other => fail c.loc s!"unknown system field '{other}'" "fields: name summary max-depth extends"
    return p
  | "import" => return p
  | "def" =>
    let (name, body) := match splitAt ' ' n.rest with
      | nm :: more => (nm, trim (" ".intercalate more))
      | [] => ("", "")
    let body := if body.isEmpty && !n.children.isEmpty then
      " ".intercalate ((flatten n.children).map (·.text)) else body
    if body.isEmpty then fail n.loc "def needs a name and a constraint"
    if p.defs.any (·.1 == name) then
      fail n.loc s!"'{name}' is already defined" s!"to override an imported one, write `replace def {name} ...`"
    return { p with defs := p.defs ++ [(name, body, n.loc)] }
  | "const" =>
    let (name, value) := match splitAt ' ' n.rest with
      | nm :: more => (nm, trim (" ".intercalate more))
      | [] => ("", "")
    match natOf? value with
    | some v =>
      if !n.children.isEmpty || !isLowerName name then
        fail n.loc "const needs a lower-case name and a whole number"
      if p.consts.any (·.1 == name) then
        fail n.loc s!"'{name}' is already defined" s!"to override an imported one, write `replace const {name} ...`"
      return { p with consts := p.consts ++ [(name, v, n.loc)] }
    | none => fail n.loc "const needs a lower-case name and a whole number"
  | "block" | "ladder" =>
    let kind := if n.head == "block" then SetKind.block else .ladder
    let (name, params) ← parseSignature n.rest n.loc
    let b ← parseBody n.children
    if b.isPartial then fail n.loc "`partial` is for an `on` situation"
    if p.blocks.any (·.1 == name) then
      fail n.loc s!"{n.head} '{name}' is already declared"
    let rs : RuleSet :=
      { name := name
        params := params
        items := b.items
        loc := n.loc
        kind := kind
        cover := b.cover || kind == .ladder
        domain := b.domain
        trump := b.trump }
    return { p with blocks := p.blocks ++ [(name, rs)] }
  | "open" =>
    let b ← parseBody n.children
    if b.isPartial then fail n.loc "`partial` is for an `on` situation"
    match p.root with
    | some r =>
      let r : RuleSet := { r with items := r.items ++ b.items, cover := r.cover || b.cover }
      return { p with root := some r }
    | none =>
      let r : RuleSet :=
        { name := "__root__"
          items := b.items
          loc := n.loc
          kind := .root
          cover := b.cover
          domain := b.domain
          trump := b.trump }
      return { p with root := some r }
  | "on" =>
    let guard := trim n.rest
    if guard.isEmpty then fail n.loc "`on` needs a situation"
    if p.situations.any (guardKey ·.guard == guardKey guard) then
      fail n.loc "this situation is already described" "to override an imported one, write `replace on ...`"
    let b ← parseBody n.children
    let rs : RuleSet :=
      { name := s!"on {guard}"
        items := b.items
        loc := n.loc
        kind := .on
        cover := b.cover
        fallback := b.fallback
        isPartial := b.isPartial
        domain := b.domain
        trump := b.trump
        guard := guard }
    return { p with situations := p.situations ++ [rs] }
  | "condition" =>
    let (header, body) := splitHeader n
    if header.isEmpty then fail n.loc "`condition` needs a name"
    if p.conditions.any (·.header == header) then
      fail n.loc s!"condition '{" ".intercalate header}' is already declared" "to override it, write `replace condition ...`"
    return { p with conditions := p.conditions ++ [⟨header, body, n.loc⟩] }
  | "class" =>
    let (header, body) := splitHeader n
    match header with
    | [name] =>
      if p.classes.any (·.name == name) then
        fail n.loc s!"class '{name}' is already declared" "to override it, write `replace class ...`"
      return { p with classes := p.classes ++ [⟨name, body, n.loc⟩] }
    | _ => fail n.loc "`class` takes one name, then what it is: class 1-major  level 1, strain H S"
  | other => fail n.loc s!"unknown declaration '{other}'" "declarations: system import def const block ladder open on replace remove extend"

/-- The node a `replace`, `remove` or `extend` wraps. -/
def inner (n : Node) : Node := .mk n.rest n.loc n.indent n.children

def parseReplace (p : Program) (n : Node) (changed : List String) : Parse (Program × List String) := do
  let i := inner n
  let (kind, rest) := (i.head, i.rest)
  let (name, exists_) ← match kind with
    | "def" => pure ((words rest).headD "", p.defs.any (·.1 == (words rest).headD ""))
    | "const" => pure ((words rest).headD "", p.consts.any (·.1 == (words rest).headD ""))
    | "ladder" | "block" => do
      let (nm, _) ← parseSignature rest n.loc
      let k := if kind == "block" then SetKind.block else .ladder
      pure (nm, p.blocks.any fun (b, rs) => b == nm && rs.kind == k)
    | "on" => pure (guardKey rest, p.situations.any (guardKey ·.guard == guardKey rest))
    | "open" => pure ("", p.root.isSome)
    | "condition" =>
      let h := (splitHeader i).1
      pure (" ".intercalate h, p.conditions.any (·.header == h))
    | "class" =>
      let h := (splitHeader i).1
      pure (" ".intercalate h, p.classes.any ([·.name] == h))
    | _ =>
      let hint := "replace def <name>, const <name>, ladder <name>, block <name>, on <guard>, or open"
      fail n.loc s!"cannot replace '{kind}'" hint
  let target := trim s!"{kind} {name}"
  if !exists_ then fail n.loc s!"`replace {target}`: there is no {target} to replace"
  if changed.contains target then fail n.loc s!"{target} is already replaced or removed"
  let changed := changed ++ [target]
  match kind with
  | "def" => return (← parseDecl { p with defs := p.defs.filter (·.1 != name) } i, changed)
  | "const" => return (← parseDecl { p with consts := p.consts.filter (·.1 != name) } i, changed)
  | "ladder" | "block" =>
    let q ← parseDecl { p with blocks := p.blocks.filter (·.1 != name) } i
    return (q, changed)
  | "on" =>
    let idx := (p.situations.findIdx? (guardKey ·.guard == name)).getD 0
    let q ← parseDecl { p with situations := p.situations.eraseIdx idx } i
    let added := q.situations.getLast!
    return ({ q with situations := q.situations.dropLast.insertIdx idx added }, changed)
  | "condition" =>
    let h := (splitHeader i).1
    return (← parseDecl { p with conditions := p.conditions.filter (·.header != h) } i, changed)
  | "class" =>
    let h := (splitHeader i).1
    return (← parseDecl { p with classes := p.classes.filter ([·.name] != h) } i, changed)
  | _ => return (← parseDecl { p with root := none } i, changed)

def parseRemove (p : Program) (n : Node) (changed : List String) : Parse (Program × List String) := do
  let i := inner n
  if i.head != "on" then
    fail n.loc s!"cannot remove '{i.head}'" "remove on <guard>; to change a def, const, ladder, block or open, replace it"
  if !n.children.isEmpty then fail n.loc "`remove` takes no body" "to change the situation, replace it"
  let key := guardKey i.rest
  match p.situations.findIdx? (guardKey ·.guard == key) with
  | none => fail n.loc s!"`remove on {key}`: there is no on {key} to remove"
  | some idx =>
    if changed.contains s!"on {key}" then fail n.loc s!"on {key} is already replaced or removed"
    return ({ p with situations := p.situations.eraseIdx idx }, changed ++ [s!"on {key}"])

def parseExtend (p : Program) (n : Node) : Parse Program := do
  let i := inner n
  if i.head != "on" then
    fail n.loc s!"cannot extend '{i.head}'" "extend on <guard>; to change a def, const, ladder, block or open, replace it"
  let key := guardKey i.rest
  match p.situations.findIdx? (guardKey ·.guard == key) with
  | none => fail n.loc s!"`extend on {key}`: there is no on {key} to extend"
  | some idx =>
    let b ← parseBody i.children
    if !b.domain.isEmpty || !b.trump.isEmpty then
      fail n.loc "`extend` adds rules, `cover`, `fallback` and `partial`" "to change a situation's domain or trump, replace it"
    let t := p.situations[idx]!
    let t : RuleSet :=
      { t with
        items := t.items ++ b.items
        cover := t.cover || b.cover
        fallback := t.fallback || b.fallback
        isPartial := t.isPartial || b.isPartial }
    return { p with situations := p.situations.set idx t }

/-- Every declaration in `forests`, read on top of `base`. -/
def parseProgram (forests : List (List Node)) (base : Program := {}) : Parse Program := do
  let nodes := forests.flatten
  let mut p := base
  for n in nodes do
    if n.head != "replace" && n.head != "remove" && n.head != "extend" then
      p ← parseDecl p n
  let mut changed : List String := []
  for n in nodes do
    if n.head == "remove" then
      (p, changed) ← parseRemove p n changed
    else if n.head == "replace" then
      (p, changed) ← parseReplace p n changed
  for n in nodes do
    if n.head == "extend" then
      p ← parseExtend p n
  return p

end Bid.Surface
