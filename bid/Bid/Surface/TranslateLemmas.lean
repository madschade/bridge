import Bid.Surface.Translate

/-!
What translation makes of a program. `contextualise` gives a rule its set's
domain and trump (`contextualise_eq`); `bindArgs` binds a block's parameters
to an invocation's arguments, positional then named (`bindArgs_ok`); `splice`
is each item's rules in order, a `use` the used block's rules with its
arguments filled in, spliced in turn, in the block's domain and trump
(`splice_eq`); `rule` reads a call rule as the core rule with its call,
guard, needs for each agreed suit, priority and force (`rule_ok`). A
translation step that only reports (`Reports`) gives the same whatever
problems came before: `rules` gives the spliced rules each read by `rule`,
the unreadable left out (`rules_reports`); `situations` an `on` set's
situations, one for each value of its guard's variables whose guard can hold
(`situations_reports`); `translate` the system of the `open` set's rules and
domain and every `on` set's situations, most specific first (`translate_ok`).
-/

namespace Bid.Surface

/-- A rule's constraint within a set's `domain`: the domain alone if the rule
has none, both if it has one. -/
def withDomain (domain needs : String) : String :=
  if domain.isEmpty then needs
  else if (trim needs).isEmpty then domain
  else s!"({domain}), ({needs})"

/-- `contextualise` gives a rule its set's domain, and its set's trump if the
set names one. -/
theorem contextualise_eq (r : Placed') (trump domain : String) :
    contextualise r trump domain =
      ⟨{ r.rule with needs := withDomain domain r.rule.needs }, if trump.isEmpty then r.trump else trump⟩ := by
  unfold contextualise withDomain
  by_cases ht : trump.isEmpty <;> by_cases hd : domain.isEmpty <;> simp [ht, hd]

theorem bindArgs_forIn (named out : List (String × String)) (loc : Loc) (name : String)
    (h : ((out ++ named).map (·.1)).Nodup) :
    forIn (m := Parse) named out (fun kv out =>
      if out.any (·.1 == kv.1) then do
        fail loc s!"{quoted name} got {quoted kv.1} twice"
        pure (ForInStep.yield (out ++ [(kv.1, kv.2)]))
      else pure (ForInStep.yield (out ++ [(kv.1, kv.2)]))) = .ok (out ++ named) := by
  induction named generalizing out with
  | nil => simp; rfl
  | cons kv named ih =>
    rw [List.forIn_cons]
    have hnew : out.any (·.1 == kv.1) = false := by
      rw [Bool.eq_false_iff]; intro ha
      simp only [List.any_eq_true, beq_iff_eq] at ha
      obtain ⟨x, hx, he⟩ := ha
      simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at h
      exact h.2.2 x.1 (List.mem_map_of_mem hx) kv.1 (by simp) he
    simp only [hnew, Bool.false_eq_true, ↓reduceIte, pure_bind]
    rw [ih (out ++ [kv]) (by simpa using h)]
    simp

/-- `bindArgs` binds a block's parameters to an invocation's arguments: the
positional ones to the first parameters, in order, then the named ones; when
there are no more positional arguments than parameters, no parameter bound
twice, each bound, and each name a parameter. -/
theorem bindArgs_ok (rs : RuleSet) (inv : Invocation) (hlen : inv.positional.length ≤ rs.params.length)
    (hnd : ((rs.params.zip inv.positional ++ inv.named).map (·.1)).Nodup)
    (hcov : ∀ x ∈ rs.params, x ∈ (rs.params.zip inv.positional ++ inv.named).map (·.1))
    (hin : ∀ kv ∈ inv.named, kv.1 ∈ rs.params) :
    bindArgs rs inv = .ok (rs.params.zip inv.positional ++ inv.named) := by
  unfold bindArgs
  have hgt : ¬ inv.positional.length > rs.params.length := by omega
  simp only [hgt, ↓reduceIte]
  rw [bindArgs_forIn inv.named _ rs.loc inv.name hnd]
  have hm : (rs.params.filter fun x => !(rs.params.zip inv.positional ++ inv.named).any (·.1 == x)).isEmpty = true := by
    rw [List.isEmpty_iff, List.filter_eq_nil_iff]
    intro x hx
    obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp (hcov x hx)
    simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true, beq_iff_eq]
    exact fun h => h ⟨kv, hkv, rfl⟩
  have he : ((rs.params.zip inv.positional ++ inv.named).filter fun x => !rs.params.contains x.1).isEmpty = true := by
    rw [List.isEmpty_iff, List.filter_eq_nil_iff]
    intro kv hkv
    simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
    rcases List.mem_append.mp hkv with h | h
    · exact fun hn => hn (List.of_mem_zip h).1
    · exact fun hn => hn (hin kv h)
  simp only [bind, Except.bind, hm, he, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- What one `use` in set `rs` splices in: a cycle, an unknown block or bad
arguments reported and nothing; else the block's rules, its arguments filled
in, spliced in turn, each with the block's domain and its trump or the set's. -/
def spliceUse (p : Program) (rs : RuleSet) (seen : List String) (inv : Invocation) (loc : Loc) :
    Tr (List Placed') :=
  if seen.contains inv.name then do
    report ⟨some loc, s!"`use` cycle: {" -> ".intercalate (seen ++ [inv.name])}", ""⟩
    pure []
  else
    match p.blocks.lookup inv.name with
    | none => do
      let hint := match closeMatch inv.name (p.blocks.map (·.1)) with
        | some near => s!"did you mean {quoted near}?"
        | none => "declare it with `block` or `ladder`"
      report ⟨some loc, s!"no block or ladder named {quoted inv.name}", hint⟩
      pure []
    | some sub =>
      match bindArgs sub inv with
      | .error e => do report e; pure []
      | .ok args => do
        let sub := { sub.fill args (guard := false) with params := [] }
        let trump := if sub.trump.isEmpty then rs.trump else sub.trump
        let cs ← splice p sub (seen ++ [inv.name])
        pure (cs.map (contextualise · trump sub.domain))

/-- What one item of set `rs` splices in: a rule with the set's trump, or a
`use`'s rules. -/
def spliceItem (p : Program) (rs : RuleSet) (seen : List String) : Item → Tr (List Placed')
  | .rule r => pure [contextualise ⟨r, ""⟩ rs.trump ""]
  | .use inv loc => spliceUse p rs seen inv loc

theorem forIn_push {α β : Type} (l : List α) (f : α → β) (out : List β) :
    forIn (m := Tr) l out (fun a out => pure (ForInStep.yield (out ++ [f a]))) = pure (out ++ l.map f) := by
  induction l generalizing out with
  | nil => simp
  | cons a l ih => rw [List.forIn_cons]; simp [ih]

theorem forIn_parts {α β : Type} (l : List α) (g : α → Tr (List β)) (F : α → List β → Tr (ForInStep (List β)))
    (hF : ∀ a out, F a out = (do let xs ← g a; pure (ForInStep.yield (out ++ xs)))) (out : List β) :
    forIn l out F = (do let parts ← l.mapM g; pure (out ++ parts.flatten)) := by
  induction l generalizing out with
  | nil => simp
  | cons a l ih =>
    rw [List.forIn_cons, hF, List.mapM_cons]
    simp only [bind_assoc, pure_bind]
    congr 1; funext xs
    rw [ih]
    simp

/-- `splice` is each item's rules, in order. -/
theorem splice_eq (p : Program) (rs : RuleSet) (seen : List String) :
    splice p rs seen = (do let parts ← rs.items.mapM (spliceItem p rs seen); pure parts.flatten) := by
  rw [splice.eq_def]
  simp only
  rw [forIn_parts _ (spliceItem p rs seen)]
  · simp
  intro item out
  rcases item with r | ⟨inv, loc⟩
  · simp [spliceItem]
  · simp only [spliceItem, spliceUse]
    split
    · simp [*]
    · split
      · simp [*]; rfl
      · split
        · simp [*]
        · simp only [forIn_push, pure_bind]
          simp [*]

theorem byFit_lookup {β : Type} (f : Option Suit → β) (fit : Option Suit) :
    (([none] ++ Suit.all.map some).map fun x => (x, f x)).lookup fit = some (f fit) := by
  rcases fit with _ | s
  · rfl
  · cases s <;> rfl

/-- `rule` reads a call rule whose call pattern reads, and whose `if` reads if
it has one, as the core rule: that call, that guard simplified, its needs for
each suit the side may have agreed read with its set's trump or else that
suit, its priority and force. -/
theorem rule_ok (env : TEnv) (placed : Placed') (call : CallPattern) (g : Bid.Surface.SGuard)
    (hc : parseCallPattern placed.rule.pattern placed.rule.loc = .ok call)
    (hg : placed.rule.guard.isEmpty = false →
      parseClauses env.guards placed.rule.guard placed.rule.loc (rule := true) = .ok g) :
    ∃ R, rule env placed = .ok R ∧ R.call = call ∧
      R.guard = (if placed.rule.guard.isEmpty then .yes else (simplify (g.instantiate [] []).1).getD (.not .yes)) ∧
      (∀ fit, R.needs fit = (parseNeeds placed.rule.needs
        { defs := env.defs, trump := (suitOf placed.trump).or fit } placed.rule.loc).toOption) ∧
      R.priority = (if placed.rule.priority.isEmpty then 0 else (intOf? placed.rule.priority).getD 0) ∧
      R.force = forceOf placed.rule.force := by
  unfold rule
  simp only [hc, bind, Except.bind]
  by_cases he : placed.rule.guard.isEmpty
  · simp only [he, ↓reduceIte, pure, Except.pure]
    refine ⟨_, rfl, rfl, rfl, fun fit => ?_, rfl, rfl⟩
    simp only [byFit_lookup]; rfl
  · have hg' := hg (by simpa using he)
    simp only [he, Bool.false_eq_true, ↓reduceIte, hg', pure, Except.pure]
    refine ⟨_, rfl, rfl, rfl, fun fit => ?_, rfl, rfl⟩
    simp only [byFit_lookup]; rfl

/-- A translation step that only reports: from any problems so far, it gives
`v` and adds the problems it finds, the same whatever came before. -/
def Reports {α : Type} (x : Tr α) (v : α) : Prop := ∃ e : List SourceError, ∀ s, x.run s = (v, s ++ e)

theorem Reports.pure' {α : Type} (a : α) : Reports (pure a : Tr α) a := ⟨[], fun s => by simp; rfl⟩

theorem Reports.report' (err : SourceError) : Reports (report err) () := ⟨[err], fun _ => rfl⟩

theorem Reports.bind' {α β : Type} {x : Tr α} {v : α} {f : α → Tr β} {w : β}
    (hx : Reports x v) (hf : Reports (f v) w) : Reports (x >>= f) w := by
  obtain ⟨e, hx⟩ := hx
  obtain ⟨e', hf⟩ := hf
  refine ⟨e ++ e', fun s => ?_⟩
  show (f (x.run s).1).run (x.run s).2 = _
  rw [hx s]; simp only; rw [hf]; simp

theorem Reports.map' {α β : Type} {x : Tr α} {v : α} (g : α → β) (hx : Reports x v) : Reports (g <$> x) (g v) := by
  rw [← bind_pure_comp]; exact hx.bind' (Reports.pure' _)

theorem Reports.of_eq {α : Type} {x : Tr α} {v w : α} (h : Reports x v) (e : v = w) : Reports x w := e ▸ h

/-- What a step only reporting gives. -/
def Tr.val {α : Type} (x : Tr α) : α := (x.run []).1

theorem Reports.val {α : Type} {x : Tr α} {v : α} (h : Reports x v) : x.val = v := by
  obtain ⟨e, h⟩ := h; simp [Tr.val, h []]

theorem mapM_reports {α β : Type} (f : α → Tr β) (hf : ∀ a, Reports (f a) (f a).val) (l : List α) :
    Reports (l.mapM f) (l.map fun a => (f a).val) := by
  induction l with
  | nil => exact Reports.pure' _
  | cons a l ih =>
    rw [List.mapM_cons, List.map_cons]
    exact (hf a).bind' (Reports.bind' ih (Reports.pure' _))

theorem forIn_reports {α β : Type} (l : List α) (F : α → List β → Tr (ForInStep (List β))) (g : α → List β)
    (hF : ∀ a out, Reports (F a out) (.yield (out ++ g a))) (out : List β) :
    Reports (forIn l out F) (out ++ l.flatMap g) := by
  induction l generalizing out with
  | nil => exact Reports.of_eq (Reports.pure' out) (by simp)
  | cons a l ih =>
    rw [List.forIn_cons]
    exact (hF a out).bind' (Reports.of_eq (ih (out ++ g a)) (by simp))

theorem reports_val_of {α : Type} {x : Tr α} (h : ∃ v, Reports x v) : Reports x x.val := by
  obtain ⟨v, h⟩ := h; exact h.val ▸ h

/-- `splice` only reports. -/
theorem splice_reports (p : Program) : ∀ (k : Nat) (rs : RuleSet) (seen : List String),
    ((p.blocks.map (·.1)).filter fun x => !seen.contains x).length = k →
    Reports (splice p rs seen) (splice p rs seen).val := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro rs seen hk
    apply reports_val_of
    rw [splice_eq]
    have hi : ∀ item, Reports (spliceItem p rs seen item) (spliceItem p rs seen item).val := by
      intro item
      apply reports_val_of
      rcases item with r | ⟨inv, loc⟩
      · exact ⟨_, Reports.pure' _⟩
      · simp only [spliceItem, spliceUse]
        split
        · exact ⟨_, (Reports.report' _).bind' (Reports.pure' _)⟩
        · rename_i hs
          split
          · exact ⟨_, (Reports.report' _).bind' (Reports.pure' _)⟩
          · rename_i sub hb
            split
            · exact ⟨_, (Reports.report' _).bind' (Reports.pure' _)⟩
            · rename_i args _
              have hlt := fewer_unseen _ _ _ (mem_keys_of_lookup hb) (by simpa using hs)
              exact ⟨_, (ih _ (hk ▸ hlt) { sub.fill args (guard := false) with params := [] }
                (seen ++ [inv.name]) rfl).bind' (Reports.pure' _)⟩
    exact ⟨_, (mapM_reports _ hi rs.items).bind' (Reports.pure' _)⟩

theorem filterMap_flatMap {α β : Type} (f : α → Option β) (l : List α) :
    l.filterMap f = l.flatMap fun a => (f a).toList := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : f a <;> simp [h, ih]

/-- `rules` only reports, and gives the spliced call rules each read by
`rule`, the ones that cannot be read left out. -/
theorem rules_reports (p : Program) (env : TEnv) (rs : RuleSet) :
    Reports (rules p env rs) ((splice p rs).val.filterMap fun pl => (rule env pl).toOption) := by
  unfold rules
  refine (splice_reports p _ rs [] rfl).bind' ?_
  rw [bind_pure]
  refine Reports.of_eq (forIn_reports _ _ (fun pl => (rule env pl).toOption.toList) (fun pl out => ?_) [])
    (by rw [filterMap_flatMap]; simp)
  dsimp only
  cases hr : rule env pl with
  | ok rl =>
    split
    · exact (Reports.report' _).bind' (Reports.of_eq (Reports.pure' _) (by simp [Except.toOption]))
    · exact Reports.of_eq (Reports.pure' _) (by simp [Except.toOption])
  | error err =>
    split
    · exact (Reports.report' _).bind' ((Reports.report' _).bind' (Reports.of_eq (Reports.pure' _)
        (by simp [Except.toOption])))
    · exact (Reports.report' _).bind' (Reports.of_eq (Reports.pure' _) (by simp [Except.toOption]))

/-- `domainOf` only reports, and gives a set's domain read as a constraint,
any hand where it has none or it cannot be read. -/
theorem domainOf_reports (env : TEnv) (rs : RuleSet) :
    Reports (domainOf env rs) (if (trim rs.domain).isEmpty then .any else
      match parseNeeds rs.domain { defs := env.defs, trump := suitOf rs.trump, totals := false } rs.loc with
      | .ok n => n.resolve default
      | .error _ => .any) := by
  unfold domainOf
  split
  · exact Reports.pure' _
  · split
    · rename_i h; simp only [h]; exact Reports.pure' _
    · rename_i h; simp only [h]; exact (Reports.report' _).bind' (Reports.pure' _)

/-- The rule set an `on` set is for one value of its variables: their letters
filled in. -/
def filledFor (rs : RuleSet) (σ : List (String × Strain)) : RuleSet :=
  { rs.fill (σ.map fun (x, t) => (x, letterOf t)) (guard := false) with params := [] }

/-- The situation an `on` set gives for one value of its variables, with the
guard that value leaves. -/
def situationFor (p : Program) (env : TEnv) (rs : RuleSet) (σ : List (String × Strain)) (guard : Guard) :
    Situation :=
  let filled := filledFor rs σ
  { source := s!"{rs.loc}", kind := "on", guardText := rs.guard, name := rs.name, domainText := filled.domain,
    trumpText := filled.trump, guard, specificity := specificity rs.guard, fallback := rs.fallback,
    isPartial := rs.isPartial, cover := rs.cover, domain := (domainOf env filled).val,
    rules := (rules p env filled).val }

/-- `situations` only reports, and gives an `on` set whose guard reads as one
situation for each value of its guard's variables whose guard can hold, in
order; none if the guard cannot be read. -/
theorem situations_reports (p : Program) (env : TEnv) (rs : RuleSet) :
    Reports (situations p env rs) (match parseClauses env.guards rs.guard rs.loc with
      | .error _ => []
      | .ok g => (assignments g.binds).filterMap fun σ =>
          (simplify (g.instantiate σ []).1).map (situationFor p env rs σ)) := by
  unfold situations
  cases hg : parseClauses env.guards rs.guard rs.loc with
  | error e => exact (Reports.report' _).bind' (Reports.pure' _)
  | ok g =>
    simp only
    rw [bind_pure]
    refine Reports.of_eq (forIn_reports _ _ (fun σ => ((simplify (g.instantiate σ []).1).map
      (situationFor p env rs σ)).toList) (fun σ out => ?_) []) (by rw [filterMap_flatMap]; simp)
    split
    · rename_i h; rw [h]; exact Reports.of_eq (Reports.pure' _) (by simp)
    · rename_i guard h
      rw [h]
      exact (reports_val_of ⟨_, domainOf_reports env _⟩).bind' ((reports_val_of ⟨_, rules_reports p env _⟩).bind'
        (Reports.of_eq (Reports.pure' _) (by simp [situationFor, filledFor])))

theorem forIn_mapM_push {α β γ : Type} (l : List α) (F : α → Parse γ) (k : α → γ → β) (acc : List β) :
    forIn l acc (fun a acc => do let x ← F a; pure (ForInStep.yield (acc ++ [k a x]))) =
      (do let xs ← l.mapM (fun a => k a <$> F a); pure (acc ++ xs)) := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    rw [List.forIn_cons, List.mapM_cons]
    cases hF : F a with
    | error e => rfl
    | ok x =>
      rw [show (Except.ok x : Parse γ) = pure x from rfl, pure_bind, map_pure, pure_bind, pure_bind]
      simp only
      rw [ih]
      simp

theorem Reports.run_fst {α : Type} {x : Tr α} {v : α} (h : Reports x v) (s : List SourceError) :
    (x.run s).1 = v := by
  obtain ⟨e, h⟩ := h; rw [h s]

theorem Reports.modify' (errs : List SourceError) : Reports (modify (· ++ errs) : Tr Unit) () :=
  ⟨errs, fun _ => rfl⟩

/-- `translate` gives, for a program whose classes and `def`s read and which
has an `open`, the system whose root is the `open` set's rules and domain and
whose situations are each `on` set's, most specific first and in the order
written among equals. -/
theorem translate_ok (p : Program) (classes : List (String × CallClass)) (defs : List (String × Needs))
    (r : RuleSet) (hcl : p.classes.mapM (fun c => (c.name, ·) <$> parseClassBody c.body c.loc) = .ok classes)
    (hd : resolveDefs p.defs = .ok defs) (hr : p.root = some r) :
    let env : TEnv := { guards := { conditions := p.conditions, classes }, defs, readTags := tagsRead p }
    ∃ errs, translate p = .ok ({
      root := { source := toString r.loc, kind := "root", guardText := r.guard, name := r.name,
                domainText := r.domain, trumpText := r.trump, cover := r.cover, domain := (domainOf env r).val,
                rules := (rules p env r).val },
      situations := (p.situations.flatMap fun rs => (situations p env rs).val).mergeSort
        (fun a b => decide (a.specificity ≥ b.specificity)),
      maxDepth := p.maxDepth }, errs) := by
  intro env
  unfold translate
  dsimp only
  rw [forIn_mapM_push p.classes (fun c => parseClassBody c.body c.loc) (fun c x => (c.name, x)) [], hcl,
    show (Except.ok classes : Parse _) = pure classes from rfl, pure_bind, pure_bind, List.nil_append, hd,
    show (Except.ok defs : Parse _) = pure defs from rfl, pure_bind, hr]
  dsimp only
  rw [pure_bind]
  have hts : Reports (forIn (p.situations.map fun rs => Task.spawn fun _ => (situations p env rs).run [])
      ([] : List Situation) fun t acc => match t.get with
        | (found, errors) => do modify (· ++ errors); pure (ForInStep.yield (acc ++ found)))
      (p.situations.flatMap fun rs => (situations p env rs).val) := by
    refine Reports.of_eq (forIn_reports _ _ (fun t => t.get.1) (fun t acc => ?_) []) ?_
    · exact (Reports.modify' _).bind' (Reports.pure' _)
    · simp [List.flatMap_map, Tr.val]; rfl
  split
  rename_i sys errs h
  refine ⟨errs, ?_⟩
  suffices hs : sys = _ by rw [hs]; rfl
  have h1 := congrArg Prod.fst h
  simp only at h1
  rw [← h1]
  apply Reports.run_fst
  exact (reports_val_of ⟨_, rules_reports p env r⟩).bind' ((reports_val_of ⟨_, domainOf_reports env r⟩).bind'
    (hts.bind' (Reports.pure' _)))

end Bid.Surface
