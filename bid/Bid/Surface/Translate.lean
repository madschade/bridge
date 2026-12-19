import Bid.Surface.Guard
import Bid.Surface.Load

/-!
Translating a program into a core `System`, which is what the program means:
there is no other definition of the `.bid` language (ARCHITECTURE.md, "What a
system means"). Each `on` set becomes one
situation for each value of the variables its guard binds, its rules' text
filled in with those values; a value whose guard can never hold is dropped.
A rule set's `use` lines are its blocks' and ladders' rules, spliced in with
their arguments, `domain` and `trump`. Each call rule becomes a core rule.

A rule that cannot be translated (an unreadable call or `if`, a priority that
is not a number) is left out, and the problem reported.
-/

namespace Bid.Surface

/-- The strains a variable can be bound to, and the letter each is written. -/
def strainLetters : List (String × Strain) :=
  [("C", .suit .clubs), ("D", .suit .diamonds), ("H", .suit .hearts), ("S", .suit .spades),
   ("N", .notrump)]

/-- Every way to give each variable a strain. -/
def assignments : List String → List (List (String × Strain))
  | [] => [[]]
  | x :: xs => (assignments xs).flatMap fun σ => strainLetters.map fun (_, t) => (x, t) :: σ

def letterOf (t : Strain) : String :=
  match strainLetters.find? (·.2 == t) with
  | some (l, _) => l
  | none => "?"

/-- A guard with its constant parts worked out: a comparison of two values
known already, and `and`, `or`, `not` of known parts. None when the guard
can never hold. -/
def simplify : Guard → Option Guard
  | .yes => some .yes
  | .not .yes => none
  | .not g => match simplify g with
    | none => some .yes
    | some .yes => none
    | some g => some (.not g)
  | .and g h => match simplify g, simplify h with
    | some .yes, x | x, some .yes => x
    | some g, some h => some (.and g h)
    | _, _ => none
  | .or g h => match simplify g, simplify h with
    | some .yes, _ | _, some .yes => some .yes
    | some g, none | none, some g => some g
    | some g, some h => some (.or g h)
    | none, none => none
  | .cmp op (.lit a) (.lit b) => if op.holds a b then some .yes else none
  | g => some g

/-- A call rule, and the trump its set gives `sp`. -/
structure Placed' where
  rule : CallRule
  trump : String

/-- `r` with an enclosing set's trump and domain. -/
def contextualise (r : Placed') (trump domain : String) : Placed' :=
  if trump.isEmpty && domain.isEmpty then r
  else
    let needs := if domain.isEmpty then r.rule.needs
      else if (trim r.rule.needs).isEmpty then domain
      else s!"({domain}), ({r.rule.needs})"
    ⟨{ r.rule with needs }, if trump.isEmpty then r.trump else trump⟩

/-- What a translation gathers besides its result: the problems found. -/
abbrev Tr := StateM (List SourceError)

def report (e : SourceError) : Tr Unit := modify (· ++ [e])

/-- A block's or ladder's parameters bound to an invocation's arguments. -/
def bindArgs (rs : RuleSet) (inv : Invocation) : Parse (List (String × String)) := do
  let loc := rs.loc
  let kind := match rs.kind with | .ladder => "ladder" | _ => "block"
  if inv.positional.length > rs.params.length then
    fail loc s!"{quoted inv.name} takes {rs.params.length} argument(s), given {inv.positional.length} positionally"
  let mut out := rs.params.zip inv.positional
  for (k, v) in inv.named do
    if out.any (·.1 == k) then fail loc s!"{quoted inv.name} got {quoted k} twice"
    out := out ++ [(k, v)]
  let missing := rs.params.filter fun x => !out.any (·.1 == x)
  if !missing.isEmpty then fail loc s!"{kind} {quoted rs.name} needs argument(s) {", ".intercalate missing}"
  let extra := out.filter fun (k, _) => !rs.params.contains k
  if !extra.isEmpty then fail loc s!"{kind} {quoted rs.name} has no parameter(s) {", ".intercalate (extra.map (·.1))}"
  return out

/-- A key `lookup` finds is among the keys. -/
theorem mem_keys_of_lookup {β : Type} {l : List (String × β)} {a : String} {b : β}
    (h : l.lookup a = some b) : a ∈ l.map (·.1) := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons x xs ih =>
    rcases x with ⟨k, v⟩
    simp only [List.lookup] at h
    split at h
    · simp_all
    · exact List.mem_cons_of_mem _ (ih h)

/-- Seeing one more of `keys` leaves fewer unseen. -/
theorem fewer_unseen (keys seen : List String) (name : String) (hk : name ∈ keys)
    (hs : seen.contains name = false) :
    (keys.filter fun k => !(seen ++ [name]).contains k).length <
      (keys.filter fun k => !seen.contains k).length := by
  have : (keys.filter fun k => !(seen ++ [name]).contains k) =
      (keys.filter fun k => !seen.contains k).filter (fun k => !(seen ++ [name]).contains k) := by
    rw [List.filter_filter]
    congr 1
    funext k
    simp only [List.contains_append]
    cases seen.contains k <;> simp
  rw [this, List.length_filter_lt_length_iff_exists]
  have hn : name ∉ seen := by simpa using hs
  exact ⟨name, by simp [List.mem_filter, hk, hn], by simp⟩

/-- The rules of `rs`, each `use` replaced by the used set's rules, which take
its `domain` and `trump`. A block already being spliced (`seen`) is a cycle,
reported; so each `use` followed sees one more block, and the blocks not yet
seen measure the work left. -/
def splice (p : Program) (rs : RuleSet) (seen : List String := []) : Tr (List Placed') := do
  let mut out := []
  for item in rs.items do
    match item with
    | .rule r => out := out ++ [contextualise ⟨r, ""⟩ rs.trump ""]
    | .use inv loc =>
      if hs : seen.contains inv.name then
        report ⟨some loc, s!"`use` cycle: {" -> ".intercalate (seen ++ [inv.name])}", ""⟩
      else
        match hb : p.blocks.lookup inv.name with
        | none =>
          let hint := match closeMatch inv.name (p.blocks.map (·.1)) with
            | some near => s!"did you mean {quoted near}?"
            | none => "declare it with `block` or `ladder`"
          report ⟨some loc, s!"no block or ladder named {quoted inv.name}", hint⟩
        | some sub =>
          match bindArgs sub inv with
          | .error e => report e
          | .ok args =>
            let sub := { sub.fill args (guard := false) with params := [] }
            let trump := if sub.trump.isEmpty then rs.trump else sub.trump
            for child in ← splice p sub (seen ++ [inv.name]) do
              out := out ++ [contextualise child trump sub.domain]
  return out
termination_by ((p.blocks.map (·.1)).filter fun k => !seen.contains k).length
decreasing_by exact fewer_unseen _ _ _ (mem_keys_of_lookup hb) (by simpa using hs)

def forceOf : Option String → Force
  | some "invitational" | some "invite" => .invitational
  | some "forcing" => .forcing
  | some "game-forcing" | some "gf" => .gameForcing
  | some "signoff" => .signoff
  | some "asking" => .asking
  | _ => .none

/-- What `translate` reads rules against. -/
structure TEnv where
  guards : GEnv
  defs : List (String × Needs)
  /-- The tags some guard names. -/
  readTags : List String := []

/-- A call rule as a core rule, or the problem with it. -/
def rule (env : TEnv) (placed : Placed') : Parse Rule := do
  let r := placed.rule
  let call ← parseCallPattern r.pattern r.loc
  let priority := if r.priority.isEmpty then 0 else (intOf? r.priority).getD 0
  let guard ← if r.guard.isEmpty then pure Guard.yes else do
    let g ← parseClauses env.guards r.guard r.loc (rule := true)
    pure (simplify (g.instantiate [] []).1 |>.getD (.not .yes))
  let fixed := suitOf placed.trump
  let byFit : List (Option Suit × Parse Needs) :=
    ([none] ++ Suit.all.map some).map fun fit =>
      let trump := fixed.or fit
      (fit, parseNeeds r.needs { defs := env.defs, trump } r.loc)
  -- Needs that cannot be read are a problem where the walk meets the rule
  -- with its call to make: a rule filled in from a situation's variables can
  -- read `N 5+`, and never be met.
  return {
    guard
    call
    needs := fun fit => (byFit.lookup fit).bind (·.toOption)
    needsProblem := fun fit => match byFit.lookup fit with
      | some (.error e) => some (e.message, e.hint)
      | _ => none
    catchAll := r.isElse && (trim r.needs).isEmpty
    isElse := r.isElse && !(trim r.needs).isEmpty
    priority
    force := forceOf r.force
    asking := if r.asking.isEmpty then none else some r.asking
    agree := suitOf r.agree
    sets := r.sets
    tag := if env.readTags.contains r.tag then r.tag else ""
    meaning := { shows := r.shows, denies := r.denies, why := r.why,
                 instruction := r.instruction, alias := r.alias, convention := r.tag }
    loc := s!"{r.loc}"
    needsText := r.needs }

/-- A rule set's rules, as core rules; the ones that cannot be read reported. -/
def rules (p : Program) (env : TEnv) (rs : RuleSet) : Tr (List Rule) := do
  let mut out := []
  for placed in ← splice p rs do
    let r := placed.rule
    -- A priority that is not a number is reported, and the rule kept at 0.
    if !r.priority.isEmpty && (intOf? r.priority).isNone then
      report ⟨some r.loc, s!"priority '{r.priority}' is not a number", "priority takes an integer, or a {param} bound to one"⟩
    match rule env placed with
    | .ok r => out := out ++ [r]
    | .error e => report e
  return out

def domainOf (env : TEnv) (rs : RuleSet) : Tr Constraint := do
  if (trim rs.domain).isEmpty then return .any
  match parseNeeds rs.domain { defs := env.defs, trump := suitOf rs.trump, totals := false } rs.loc with
  | .ok n => return n.resolve default
  | .error e => report e; return .any

/-- One `on` set as situations: one for each value of the variables its guard
binds, whose guard can hold. -/
def situations (p : Program) (env : TEnv) (rs : RuleSet) : Tr (List Situation) := do
  match parseClauses env.guards rs.guard rs.loc with
  | .error e => report e; return []
  | .ok g =>
    let mut out := []
    for σ in assignments g.binds do
      match simplify (g.instantiate σ []).1 with
      | none => pure ()
      | some guard =>
        let filled := { rs.fill (σ.map fun (x, t) => (x, letterOf t)) (guard := false) with params := [] }
        out := out ++ [{ source := s!"{rs.loc}", kind := "on", guardText := rs.guard, name := rs.name, domainText := filled.domain,
                         trumpText := filled.trump, guard, specificity := specificity rs.guard, fallback := rs.fallback,
                         isPartial := rs.isPartial, cover := rs.cover, domain := ← domainOf env filled,
                         rules := ← rules p env filled }]
    return out

/-- The tags named in guards: each `on` set's guard and each rule's `if`,
`@weak-two` naming `weak-two`. -/
def tagsRead (p : Program) : List String :=
  let sets := p.blocks.map (·.2) ++ p.situations ++ p.root.toList
  let tagsIn (s : String) : List String :=
    (splitAt ' ' (replaceStr s "," " ")).filterMap fun w =>
      if w.length > 1 && w.startsWith "@" then some (String.ofList (w.toList.drop 1)) else none
  sets.foldl (init := []) fun acc rs =>
    let own := if rs.kind == .on then tagsIn rs.guard else []
    let ruled := rs.items.foldl (init := []) fun a item => match item with
      | .rule r => a ++ tagsIn r.guard
      | _ => a
    acc ++ own ++ ruled

/-- The tags guards name that no rule carries: each where it is first named,
with the tag most like it that a rule does carry, if one is close. -/
def unknownTags (p : Program) : List SourceError := Id.run do
  let sets := p.blocks.map (·.2) ++ p.situations ++ p.root.toList
  let tagsIn (s : String) : List String :=
    (splitAt ' ' (replaceStr s "," " ")).filterMap fun w =>
      if w.length > 1 && w.startsWith "@" then some (String.ofList (w.toList.drop 1)) else none
  let mut declared : List String := []
  let mut named : List (String × Loc) := []
  for rs in sets do
    if rs.kind == .on then
      for t in tagsIn rs.guard do
        if !named.any (·.1 == t) then named := named ++ [(t, rs.loc)]
    for item in rs.items do
      if let .rule r := item then
        if !declared.contains r.tag then declared := declared ++ [r.tag]
        for t in tagsIn r.guard do
          if !named.any (·.1 == t) then named := named ++ [(t, r.loc)]
  return named.filterMap fun (t, loc) =>
    if declared.contains t then none
    else
      let hint := match closeMatch t (declared.filter (· != "")) with
        | some near => s!"did you mean @{near}?"
        | none => s!"tag the rule it means: `... @{t}`"
      some ⟨some loc, s!"no rule is tagged @{t}", hint⟩

/-- The system a program describes, and the problems met translating it. -/
def translate (p : Program) : Parse (System × List SourceError) := do
  let mut classes : List (String × CallClass) := []
  for c in p.classes do
    classes := classes ++ [(c.name, ← parseClassBody c.body c.loc)]
  let defs ← resolveDefs p.defs
  let env : TEnv := { guards := { conditions := p.conditions, classes }, defs, readTags := tagsRead p }
  let root ← match p.root with
    | some r => pure r
    | none => throw ⟨none, "no `open` declaration: nothing to compile", ""⟩
  let go : Tr System := do
    let rootRules ← rules p env root
    let rootDomain ← domainOf env root
    -- Each `on` set in its own task; their situations and problems joined
    -- in the order written, as if run one after another.
    let tasks := p.situations.map fun rs => Task.spawn fun _ => (situations p env rs).run []
    let mut sits := []
    for t in tasks do
      let (found, errors) := t.get
      sits := sits ++ found
      modify (· ++ errors)
    -- Most specific first, the order written kept among equals.
    let sorted := sits.mergeSort fun a b => a.specificity ≥ b.specificity
    return { root := { source := s!"{root.loc}", kind := "root", guardText := root.guard, name := root.name, domainText := root.domain,
                       trumpText := root.trump, rules := rootRules, domain := rootDomain, cover := root.cover },
             situations := sorted,
             maxDepth := p.maxDepth }
  let (sys, errors) := go.run (unknownTags p)
  return (sys, errors)

end Bid.Surface
