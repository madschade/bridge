import Bid.Surface.PrintDecl

/-!
A written file, read back. `WDecl` is a declaration as written (a `def`'s
constraint inline or beneath, a `condition`'s or `class`'s body `WBody`
inline, beneath or none): `WDecl.tree` its lines, `WDecl.read` what it makes
of the program read so far. Proved:
`parseDecl` reads a written declaration's node as the declaration
(`parseDecl_written`); a file of written declarations, each new when read
(`ReadsOk`), reads as each declaration in turn (`parseProgram_file`): its
text lines read as the declarations' nodes (`readNodes_lines`), and each node
as its declaration. `WChange` is a `remove`, `extend` or `replace` as
written, `WEntry` a declaration or a change: a written file of entries reads
in three passes, each declaration, then each `remove` and `replace`, then
each `extend`, each read as written (`parseProgram_entries`).
-/

namespace Bid.Surface

/-- A rule-set line as written lines: a call rule with its attribute lines
beneath, any other line alone. -/
def WItem.tree : WItem → WLine
  | .rule w => .mk (joinAt ' ' w.headWords) ((w.attrs.map attrText).map fun t => .mk t [])
  | .use inv => .mk (joinAt ' ' (WItem.use inv).words) []
  | .cover => .mk (joinAt ' ' WItem.cover.words) []
  | .fallback => .mk (joinAt ' ' WItem.fallback.words) []
  | .partial => .mk (joinAt ' ' WItem.partial.words) []
  | .domain ws => .mk (joinAt ' ' (WItem.domain ws).words) []
  | .trump ws => .mk (joinAt ' ' (WItem.trump ws).words) []

theorem nodesOf_cons (file : String) (d n : Nat) (w : WLine) (ws : List WLine) :
    nodesOf file d n (w :: ws) = w.node file d n :: nodesOf file d (n + (w.lines d).length) ws := by
  rw [nodesOf]

theorem node_mk (file : String) (d n : Nat) (t : String) (cs : List WLine) :
    (WLine.mk t cs).node file d n = .mk t ⟨file, n⟩ (2 * d) (nodesOf file (d + 1) (n + 1) cs) := by
  rw [WLine.node]

theorem nodesOf_leaves (file : String) (d n : Nat) (ts : List String) :
    (nodesOf file d n (ts.map fun t => .mk t [])).map Node.text = ts := by
  induction ts generalizing n with
  | nil => rw [List.map_nil, nodesOf]; rfl
  | cons t ts ih => rw [List.map_cons, nodesOf_cons, List.map_cons, node_mk, ih]; rfl

/-- Written rule-set lines, as lines beneath a node, read as written. -/
theorem bodyAt_trees (file : String) (d n : Nat) (items : List WItem) (hok : ∀ it ∈ items, it.Ok) :
    Both (fun c it => it.At c ∧ it.Ok) (nodesOf file d n (items.map WItem.tree)) items := by
  induction items generalizing n with
  | nil => rw [List.map_nil, nodesOf]; exact .nil
  | cons it items ih =>
    rw [List.map_cons, nodesOf_cons]
    refine .cons ⟨?_, hok it (by simp)⟩ (ih _ (fun x hx => hok x (List.mem_cons_of_mem _ hx)))
    cases it with
    | rule w =>
      rw [WItem.tree, node_mk]
      refine ⟨rfl, ?_⟩
      exact nodesOf_leaves _ _ _ _
    | use inv => rw [WItem.tree, node_mk]; exact ⟨rfl, by rw [nodesOf]; rfl⟩
    | _ => rw [WItem.tree, node_mk]; rfl

theorem flatten_cons (a : Node) (l : List Node) : flatten (a :: l) = a :: flatten a.children ++ flatten l := by
  rw [flatten.eq_def, List.flatMap_cons, ← flatten.eq_def]

theorem flatten_nil : flatten [] = [] := by rw [flatten.eq_def]; rfl

/-- Lines beneath, each with nothing under it, flatten to themselves. -/
theorem flatten_leaves (file : String) (d n : Nat) (ts : List String) :
    (flatten (nodesOf file d n (ts.map fun t => .mk t []))).map Node.text = ts := by
  induction ts generalizing n with
  | nil => rw [List.map_nil, nodesOf, flatten_nil]; rfl
  | cons t ts ih =>
    rw [List.map_cons, nodesOf_cons, node_mk, flatten_cons]
    show (_ :: flatten (nodesOf file (d + 1) (n + 1) []) ++ _).map Node.text = _
    rw [nodesOf, flatten_nil, List.singleton_append, List.map_cons, ih]
    rfl

theorem splitHeader_beneath (n : Node) (kw : String) (header : List String) (hk : PlainWord kw)
    (hh : header ≠ []) (ph : ∀ x ∈ header, PlainWord x) (hn : n.text = joinAt ' ' (kw :: header)) :
    n.head = kw ∧ splitHeader n = (header, " ".intercalate ((flatten n.children).map (·.text))) := by
  have pk := plain_kw kw header hk ph
  refine ⟨head_words n kw header pk hn, ?_⟩
  have hc : splitOnStr (joinAt ' ' header) "  " = [joinAt ' ' header] := by
    unfold splitOnStr
    have := cutOn_joinAt header hh ph [] [] [] (by rw [cutOn.eq_def]; simp [gap])
    rw [show ("  ".toList) = gap from rfl]
    simp only [List.append_nil] at this
    rw [this]; simp
  unfold splitHeader
  simp only [rest_words n kw header pk hn, hc, words_joinAt _ hh ph]
  rfl

/-- Lines beneath as written, each its words. -/
def leafLines (ls : List (List String)) : List WLine := (ls.map (joinAt ' ')).map fun t => .mk t []

/-- The text lines beneath read as: each line, joined by spaces. -/
def leafText (ls : List (List String)) : String := " ".intercalate (ls.map (joinAt ' '))

theorem beneath_text (file : String) (d n : Nat) (ls : List (List String)) :
    " ".intercalate ((flatten (nodesOf file d n (leafLines ls))).map (·.text)) = leafText ls := by
  rw [leafLines, flatten_leaves]; rfl

/-- A `condition` line, its header's words, and its body on the lines
beneath (perhaps none), read as the condition. -/
theorem parseDecl_condition_beneath (p : Program) (file : String) (d n : Nat) (header : List String)
    (ls : List (List String)) (hh : header ≠ []) (ph : ∀ x ∈ header, PlainWord x)
    (hnew : p.conditions.any (·.header == header) = false) :
    let nd := Node.mk (joinAt ' ' ("condition" :: header)) ⟨file, n⟩ (2 * d) (nodesOf file (d + 1) (n + 1) (leafLines ls))
    parseDecl p nd = .ok { p with conditions := p.conditions ++ [⟨header, leafText ls, nd.loc⟩] } := by
  intro nd
  obtain ⟨hk, hs⟩ := splitHeader_beneath nd "condition" header ⟨by decide, by decide⟩ hh ph rfl
  have hne : header.isEmpty = false := by cases header <;> simp_all
  unfold parseDecl
  rw [hk]
  have hbt : " ".intercalate ((flatten nd.children).map (·.text)) = leafText ls := beneath_text file _ _ ls
  simp only [hs, hne, hnew, hbt, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- A `class` line, its name, and its body on the lines beneath (perhaps
none), read as the class. -/
theorem parseDecl_class_beneath (p : Program) (file : String) (d n : Nat) (name : String)
    (ls : List (List String)) (hp : PlainWord name) (hnew : p.classes.any (·.name == name) = false) :
    let nd := Node.mk (joinAt ' ' ["class", name]) ⟨file, n⟩ (2 * d) (nodesOf file (d + 1) (n + 1) (leafLines ls))
    parseDecl p nd = .ok { p with classes := p.classes ++ [⟨name, leafText ls, nd.loc⟩] } := by
  intro nd
  obtain ⟨hk, hs⟩ := splitHeader_beneath nd "class" [name] ⟨by decide, by decide⟩ (by simp) (by simpa using hp) rfl
  unfold parseDecl
  rw [hk]
  have hbt : " ".intercalate ((flatten nd.children).map (·.text)) = leafText ls := beneath_text file _ _ ls
  simp only [hs, hnew, hbt, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem leafText_ne (ls : List (List String)) (hne : ls ≠ []) (h : ∀ l ∈ ls, l ≠ [] ∧ ∀ x ∈ l, PlainWord x) :
    (leafText ls).isEmpty = false := by
  rcases ls with _ | ⟨l, ls'⟩
  · exact absurd rfl hne
  · rw [Bool.eq_false_iff]; intro he
    rw [String.isEmpty_iff] at he
    have := congrArg String.toList he
    rw [leafText, List.map_cons, String.toList_intercalate] at this
    have hl := joinAt_toList_ne l (h l (by simp)).1 (h l (by simp)).2
    rcases ls' with _ | ⟨l2, ls''⟩
    · simp at this; exact hl (by simp [this])
    · simp [List.intercalate_cons_cons] at this

/-- A `def` line, its name, and its constraint on the lines beneath, read as
the def. -/
theorem parseDecl_def_beneath (p : Program) (file : String) (d n : Nat) (name : String)
    (ls : List (List String)) (hp : PlainWord name) (hne : ls ≠ [])
    (hl : ∀ l ∈ ls, l ≠ [] ∧ ∀ x ∈ l, PlainWord x) (hnew : p.defs.any (·.1 == name) = false) :
    let nd := Node.mk (joinAt ' ' ["def", name]) ⟨file, n⟩ (2 * d) (nodesOf file (d + 1) (n + 1) (leafLines ls))
    parseDecl p nd = .ok { p with defs := p.defs ++ [(name, leafText ls, nd.loc)] } := by
  intro nd
  have pw : ∀ x ∈ ["def", name], PlainWord x := plain_kw _ _ ⟨by decide, by decide⟩ (by simpa using hp)
  have hch : nd.children.isEmpty = false := by
    rcases ls with _ | ⟨l, ls'⟩
    · exact absurd rfl hne
    · show (nodesOf file (d + 1) (n + 1) (leafLines (l :: ls'))).isEmpty = false
      rw [leafLines, List.map_cons, List.map_cons, nodesOf_cons]; rfl
  have hbt : " ".intercalate ((flatten nd.children).map (·.text)) = leafText ls := beneath_text file _ _ ls
  unfold parseDecl
  rw [head_words nd "def" [name] pw rfl]
  simp only [rest_words nd "def" [name] pw rfl]
  rw [show joinAt ' ' [name] = name by simp [joinAt], splitAt_one ' ' name (plain_noSpace hp)]
  have e0 : trim (" ".intercalate []) = "" := by decide
  have e1 : ("" : String).isEmpty = true := by decide
  simp only [e0, e1, hbt, hch, Bool.not_false, Bool.true_and, ↓reduceIte, leafText_ne ls hne hl, hnew,
    Bool.false_eq_true]
  rfl

/-- A `condition`'s or `class`'s body as written: after its header, two
spaces and `wide` more then its words, or on the lines beneath. -/
inductive WBody where
  | inline (wide : Nat) (ws : List String)
  | beneath (ls : List (List String))

/-- What a written body reads as. -/
def WBody.text : WBody → String
  | .inline _ ws => joinAt ' ' ws
  | .beneath ls => leafText ls

/-- A written body the reader reads as written: words, and no empty line. -/
def WBody.Ok : WBody → Prop
  | .inline _ ws => ws ≠ [] ∧ ∀ x ∈ ws, PlainWord x
  | .beneath ls => ∀ l ∈ ls, l ≠ [] ∧ ∀ x ∈ l, PlainWord x

/-- A header line `kw header` and its written body. -/
def WBody.tree (kw : String) (header : List String) : WBody → WLine
  | .inline wide ws => .mk (gapLine kw header wide ws) []
  | .beneath ls => .mk (joinAt ' ' (kw :: header)) (leafLines ls)

/-- A declaration as written. -/
inductive WDecl where
  | system (id : String) (fs : List WField)
  | «import» (ws : List String)
  | defn (name : String) (body : List String)
  | defBeneath (name : String) (ls : List (List String))
  | const (name : String) (v : Nat)
  | block (kw : String) (sig : WSig) (items : List WItem)
  | «open» (items : List WItem)
  | on (g : List String) (items : List WItem)
  | condition (header : List String) (body : WBody)
  | «class» (name : String) (body : WBody)

/-- A declaration's written lines. -/
def WDecl.tree : WDecl → WLine
  | .system id fs => .mk (joinAt ' ' ["system", id]) ((fs.map fun f => joinAt ' ' f.words).map fun t => .mk t [])
  | .import ws => .mk (joinAt ' ' ("import" :: ws)) []
  | .defn name body => .mk (joinAt ' ' ("def" :: name :: body)) []
  | .defBeneath name ls => .mk (joinAt ' ' ["def", name]) (leafLines ls)
  | .const name v => .mk (joinAt ' ' ["const", name, String.ofList (natDigits v)]) []
  | .block kw sig items => .mk (joinAt ' ' [kw, sig.text]) (items.map WItem.tree)
  | .open items => .mk "open" (items.map WItem.tree)
  | .on g items => .mk (joinAt ' ' ("on" :: g)) (items.map WItem.tree)
  | .condition header body => body.tree "condition" header
  | .class name body => body.tree "class" [name]

/-- A written declaration the reader reads as written. -/
def WDecl.Ok : WDecl → Prop
  | .system id fs => PlainWord id ∧ ∀ f ∈ fs, f.Ok
  | .import ws => ∀ x ∈ ws, PlainWord x
  | .defn name body => body ≠ [] ∧ ∀ x ∈ name :: body, PlainWord x
  | .defBeneath name ls => PlainWord name ∧ ls ≠ [] ∧ ∀ l ∈ ls, l ≠ [] ∧ ∀ x ∈ l, PlainWord x
  | .const name _ => PlainWord name ∧ isLowerName name = true
  | .block kw sig items => (kw = "block" ∨ kw = "ladder") ∧ sig.Ok ∧ ∀ it ∈ items, it.Ok
  | .open items => ∀ it ∈ items, it.Ok
  | .on g items => g ≠ [] ∧ (∀ x ∈ g, PlainWord x) ∧ ∀ it ∈ items, it.Ok
  | .condition header body => header ≠ [] ∧ (∀ x ∈ header, PlainWord x) ∧ body.Ok
  | .class name body => PlainWord name ∧ body.Ok

/-- A written declaration is new to the program read so far, at node `n`:
nothing of its name yet, and a block's or `open`'s body reads with no
`partial`. -/
def WDecl.Fresh (p : Program) (n : Node) : WDecl → Prop
  | .defn name _ | .defBeneath name _ => p.defs.any (·.1 == name) = false
  | .const name _ => p.consts.any (·.1 == name) = false
  | .block _ sig items => p.blocks.any (·.1 == sig.name) = false ∧ ∃ b, bodyOf n items = .ok b ∧ b.isPartial = false
  | .open items => ∃ b, bodyOf n items = .ok b ∧ b.isPartial = false
  | .on g _ => p.situations.any (guardKey ·.guard == guardKey (joinAt ' ' g)) = false
  | .condition header _ => p.conditions.any (·.header == header) = false
  | .class name _ => p.classes.any (·.name == name) = false
  | _ => True

/-- What a written declaration at node `n` makes of the program read so far. -/
def WDecl.read (p : Program) (n : Node) : WDecl → Parse Program
  | .system id fs => .ok (fs.foldl WField.apply { p with systemId := id })
  | .import _ => .ok p
  | .defn name body => .ok { p with defs := p.defs ++ [(name, joinAt ' ' body, n.loc)] }
  | .defBeneath name ls => .ok { p with defs := p.defs ++ [(name, leafText ls, n.loc)] }
  | .const name v => .ok { p with consts := p.consts ++ [(name, v, n.loc)] }
  | .block kw sig items => do
    let b ← bodyOf n items
    let kind := if kw = "block" then SetKind.block else .ladder
    pure { p with blocks := p.blocks ++ [(sig.name,
      { name := sig.name, params := sig.params, items := b.items, loc := n.loc, kind := kind,
        cover := b.cover || kind == .ladder, domain := b.domain, trump := b.trump })] }
  | .open items => do
    let b ← bodyOf n items
    pure { p with root := some (match p.root with
      | some r => { r with items := r.items ++ b.items, cover := r.cover || b.cover }
      | none => { name := "__root__", items := b.items, loc := n.loc, kind := .root, cover := b.cover,
                  domain := b.domain, trump := b.trump }) }
  | .on g items => do
    let b ← bodyOf n items
    pure { p with situations := p.situations ++ [{
      name := s!"on {joinAt ' ' g}", items := b.items, loc := n.loc, kind := .on, cover := b.cover,
      fallback := b.fallback, isPartial := b.isPartial, domain := b.domain, trump := b.trump,
      guard := joinAt ' ' g }] }
  | .condition header body => .ok { p with conditions := p.conditions ++ [⟨header, body.text, n.loc⟩] }
  | .class name body => .ok { p with classes := p.classes ++ [⟨name, body.text, n.loc⟩] }

theorem fields_trees (file : String) (d n : Nat) (fs : List WField) (hok : ∀ f ∈ fs, f.Ok) :
    Both (fun c f => c.text = joinAt ' ' f.words ∧ f.Ok)
      (nodesOf file d n ((fs.map fun f => joinAt ' ' f.words).map fun t => .mk t [])) fs := by
  induction fs generalizing n with
  | nil => rw [List.map_nil, List.map_nil, nodesOf]; exact .nil
  | cons f fs ih =>
    rw [List.map_cons, List.map_cons, nodesOf_cons, node_mk]
    exact .cons ⟨rfl, hok f (by simp)⟩ (ih _ (fun x hx => hok x (List.mem_cons_of_mem _ hx)))

/-- `parseDecl` reads a written declaration's first node as the declaration. -/
theorem parseDecl_written (w : WDecl) (hw : w.Ok) (file : String) (d n : Nat) (p : Program)
    (hf : w.Fresh p (w.tree.node file d n)) :
    parseDecl p (w.tree.node file d n) = w.read p (w.tree.node file d n) := by
  cases w with
  | system id fs =>
    rw [WDecl.tree, node_mk] at hf ⊢
    exact parseDecl_system p _ id fs hw.1 rfl (fields_trees file _ _ fs hw.2)
  | «import» ws =>
    rw [WDecl.tree, node_mk]; exact parseDecl_import p _ ws hw rfl
  | defn name body =>
    rw [WDecl.tree, node_mk] at hf ⊢; exact parseDecl_def p _ name body hw.1 hw.2 rfl hf
  | const name v =>
    rw [WDecl.tree, node_mk] at hf ⊢
    exact parseDecl_const p _ name v hw.1 hw.2 rfl (by rw [nodesOf]; rfl) hf
  | block kw sig items =>
    rw [WDecl.tree, node_mk] at hf ⊢
    obtain ⟨hnew, b, hbo, hpart⟩ := hf
    have hb : BodyAt (.mk (joinAt ' ' [kw, sig.text]) ⟨file, n⟩ (2 * d) (nodesOf file (d + 1) (n + 1)
      (items.map WItem.tree))) items := bodyAt_trees file _ _ items hw.2.2
    rw [parseDecl_block p _ kw sig items b hw.1 hw.2.1 rfl hb hbo hpart hnew,
      WDecl.read, hbo]
    rfl
  | «open» items =>
    rw [WDecl.tree, node_mk] at hf ⊢
    obtain ⟨b, hbo, hpart⟩ := hf
    have hb : BodyAt (.mk "open" ⟨file, n⟩ (2 * d) (nodesOf file (d + 1) (n + 1)
      (items.map WItem.tree))) items := bodyAt_trees file _ _ items hw
    rw [parseDecl_open p _ items b rfl hb hbo hpart, WDecl.read, hbo]
    rfl
  | on g items =>
    rw [WDecl.tree, node_mk] at hf ⊢
    exact parseDecl_on p _ g items hw.1 hw.2.1 rfl (bodyAt_trees file _ _ items hw.2.2) hf
  | defBeneath name ls =>
    rw [WDecl.tree, node_mk] at hf ⊢; exact parseDecl_def_beneath p file d n name ls hw.1 hw.2.1 hw.2.2 hf
  | condition header body =>
    cases body with
    | inline wide ws =>
      rw [WDecl.tree, WBody.tree, node_mk] at hf ⊢
      exact parseDecl_condition p _ header wide ws hw.1 hw.2.2.1 hw.2.1 hw.2.2.2 rfl hf
    | beneath ls =>
      rw [WDecl.tree, WBody.tree, node_mk] at hf ⊢
      exact parseDecl_condition_beneath p file d n header ls hw.1 hw.2.1 hf
  | «class» name body =>
    cases body with
    | inline wide ws =>
      rw [WDecl.tree, WBody.tree, node_mk] at hf ⊢
      exact parseDecl_class p _ name wide ws hw.2.1 hw.1 hw.2.2 rfl hf
    | beneath ls =>
      rw [WDecl.tree, WBody.tree, node_mk] at hf ⊢
      exact parseDecl_class_beneath p file d n name ls hw.1 hf

/-- A written declaration's first word. -/
def WDecl.kw : WDecl → String
  | .system .. => "system"
  | .import .. => "import"
  | .defn .. | .defBeneath .. => "def"
  | .const .. => "const"
  | .block kw .. => kw
  | .open .. => "open"
  | .on .. => "on"
  | .condition .. => "condition"
  | .class .. => "class"

theorem WDecl.head (w : WDecl) (hw : w.Ok) (file : String) (d n : Nat) :
    (w.tree.node file d n).head = w.kw := by
  have kp : ∀ k : String, k ∈ ["system", "import", "def", "const", "on", "block", "ladder"] → PlainWord k := by
    intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  cases w with
  | system id fs => rw [WDecl.tree, node_mk]; exact head_words _ "system" [id] (plain_kw _ _ (kp "system" (by simp)) (by simpa using hw.1)) rfl
  | «import» ws => rw [WDecl.tree, node_mk]; exact head_words _ "import" ws (plain_kw _ _ (kp "import" (by simp)) hw) rfl
  | defn name body => rw [WDecl.tree, node_mk]; exact head_words _ "def" _ (plain_kw _ _ (kp "def" (by simp)) hw.2) rfl
  | const name v =>
    rw [WDecl.tree, node_mk]
    refine head_words _ "const" [name, String.ofList (natDigits v)] (plain_kw _ _ (kp "const" (by simp)) ?_) rfl
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hw.1
    · exact digits_plain v
  | block kw sig items =>
    rw [WDecl.tree, node_mk]
    refine head_words _ kw [sig.text] (plain_kw _ _ ?_ (by simpa using sig.text_plain hw.2.1)) rfl
    rcases hw.1 with rfl | rfl
    · exact kp "block" (by simp)
    · exact kp "ladder" (by simp)
  | «open» items => rw [WDecl.tree, node_mk]; exact head_words _ "open" [] (by simp; exact ⟨by decide, by decide⟩) (by simp only [Node.text]; simp [joinAt])
  | on g items => rw [WDecl.tree, node_mk]; exact head_words _ "on" g (plain_kw _ _ (kp "on" (by simp)) hw.2.1) rfl
  | defBeneath name ls =>
    rw [WDecl.tree, node_mk]; exact head_words _ "def" [name] (plain_kw _ _ (kp "def" (by simp)) (by simpa using hw.1)) rfl
  | condition header body =>
    cases body with
    | inline wide ws =>
      rw [WDecl.tree, WBody.tree, node_mk]
      exact (splitHeader_gap _ "condition" header wide ws ⟨by decide, by decide⟩ hw.1 hw.2.2.1 hw.2.1 hw.2.2.2 rfl).1
    | beneath ls =>
      rw [WDecl.tree, WBody.tree, node_mk]
      exact (splitHeader_beneath _ "condition" header ⟨by decide, by decide⟩ hw.1 hw.2.1 rfl).1
  | «class» name body =>
    cases body with
    | inline wide ws =>
      rw [WDecl.tree, WBody.tree, node_mk]
      exact (splitHeader_gap _ "class" [name] wide ws ⟨by decide, by decide⟩ (by simp) hw.2.1 (by simpa using hw.1)
        hw.2.2 rfl).1
    | beneath ls =>
      rw [WDecl.tree, WBody.tree, node_mk]
      exact (splitHeader_beneath _ "class" [name] ⟨by decide, by decide⟩ (by simp) (by simpa using hw.1) rfl).1

theorem WDecl.kw_plain (w : WDecl) (hw : w.Ok) : w.kw ≠ "replace" ∧ w.kw ≠ "remove" ∧ w.kw ≠ "extend" := by
  cases w with
  | block kw sig items => rcases hw.1 with rfl | rfl <;> (simp only [WDecl.kw]; decide)
  | _ => simp only [WDecl.kw]; decide

/-- Each written declaration is new when read, its body reading as `Fresh`
asks, the program read so far. -/
def ReadsOk : Program → List (Node × WDecl) → Prop
  | _, [] => True
  | p, (n, w) :: r => w.Fresh p n ∧ ∀ q, w.read p n = .ok q → ReadsOk q r

theorem mem_nodesOf (file : String) (ds : List WDecl) (k : Nat) (x : Node)
    (hx : x ∈ nodesOf file 0 k (ds.map WDecl.tree)) : ∃ w ∈ ds, ∃ m, x = w.tree.node file 0 m := by
  induction ds generalizing k with
  | nil => rw [List.map_nil, nodesOf] at hx; simp at hx
  | cons w ds ih =>
    rw [List.map_cons, nodesOf_cons] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨w, by simp, k, rfl⟩
    · obtain ⟨v, hv, m, rfl⟩ := ih _ hx
      exact ⟨v, List.mem_cons_of_mem _ hv, m, rfl⟩

theorem foldlM_decls (file : String) (ds : List WDecl) (hok : ∀ w ∈ ds, w.Ok) (k : Nat) (p : Program)
    (hf : ReadsOk p ((nodesOf file 0 k (ds.map WDecl.tree)).zip ds)) :
    (nodesOf file 0 k (ds.map WDecl.tree)).foldlM parseDecl p =
      ((nodesOf file 0 k (ds.map WDecl.tree)).zip ds).foldlM (fun p nw => nw.2.read p nw.1) p := by
  induction ds generalizing k p with
  | nil => rw [List.map_nil, nodesOf]; rfl
  | cons w ds ih =>
    rw [List.map_cons, nodesOf_cons, List.zip_cons_cons, List.foldlM_cons, List.foldlM_cons]
    rw [List.map_cons, nodesOf_cons, List.zip_cons_cons] at hf
    obtain ⟨hf1, hf2⟩ := hf
    rw [parseDecl_written w (hok w (by simp)) file 0 k p hf1]
    cases hr : w.read p (w.tree.node file 0 k) with
    | error e => rfl
    | ok q => exact ih (fun x hx => hok x (List.mem_cons_of_mem _ hx)) _ q (hf2 q hr)

/-- A written file of declarations reads as each declaration in turn: its
text lines read as the declarations' nodes, and each node as its
declaration. -/
theorem parseProgram_file (file : String) (ds : List WDecl) (hok : ∀ w ∈ ds, w.Ok)
    (hl : allOk (ds.map WDecl.tree)) (base : Program)
    (hf : ReadsOk base ((nodesOf file 0 1 (ds.map WDecl.tree)).zip ds)) :
    parseProgram [readNodes (joinAt '\n' (linesOf 0 (ds.map WDecl.tree))) file] base =
      ((nodesOf file 0 1 (ds.map WDecl.tree)).zip ds).foldlM (fun p nw => nw.2.read p nw.1) base := by
  rw [readNodes_lines file _ hl, parseProgram_plain _ _ (fun x hx => by
    rw [List.flatten_singleton] at hx
    obtain ⟨w, hw, m, rfl⟩ := mem_nodesOf file ds 1 x hx
    rw [WDecl.head w (hok w hw)]
    exact w.kw_plain (hok w hw)), List.flatten_singleton]
  exact foldlM_decls file ds hok 1 base hf

/-- A `remove`, `extend` or `replace` as written. -/
inductive WChange where
  | remove (g : List String)
  | extend (g : List String) (items : List WItem)
  | replaceOn (g : List String) (items : List WItem)
  | replaceBlock (kw : String) (sig : WSig) (items : List WItem)
  | replaceDef (name : String) (body : List String)
  | replaceConst (name : String) (v : Nat)

/-- A change's written lines. -/
def WChange.tree : WChange → WLine
  | .remove g => .mk (joinAt ' ' ("remove" :: "on" :: g)) []
  | .extend g items => .mk (joinAt ' ' ("extend" :: "on" :: g)) (items.map WItem.tree)
  | .replaceOn g items => .mk (joinAt ' ' ("replace" :: "on" :: g)) (items.map WItem.tree)
  | .replaceBlock kw sig items => .mk (joinAt ' ' ["replace", kw, sig.text]) (items.map WItem.tree)
  | .replaceDef name body => .mk (joinAt ' ' ("replace" :: "def" :: name :: body)) []
  | .replaceConst name v => .mk (joinAt ' ' ["replace", "const", name, String.ofList (natDigits v)]) []

/-- A written change the reader reads as written. -/
def WChange.Ok : WChange → Prop
  | .remove g => ∀ x ∈ g, PlainWord x
  | .extend g items => (∀ x ∈ g, PlainWord x) ∧ ∀ it ∈ items, it.Ok
  | .replaceOn g items => g ≠ [] ∧ (∀ x ∈ g, PlainWord x) ∧ ∀ it ∈ items, it.Ok
  | .replaceBlock kw sig items => (kw = "block" ∨ kw = "ladder") ∧ sig.Ok ∧ ∀ it ∈ items, it.Ok
  | .replaceDef name body => body ≠ [] ∧ ∀ x ∈ name :: body, PlainWord x
  | .replaceConst name _ => PlainWord name ∧ isLowerName name = true

/-- Whether a change is an `extend`, read in the last pass. -/
def WChange.isExtend : WChange → Bool
  | .extend .. => true
  | _ => false

/-- The index of the situation a guard's words name. -/
def guardIdx (p : Program) (g : List String) : Option Nat :=
  p.situations.findIdx? (guardKey ·.guard == guardKey (joinAt ' ' g))

/-- A written `remove` or `replace` can be read at node `n`, with the program
and the changes read so far: what it names is there and not yet changed,
nothing else takes its place, and its body reads as asked. -/
def WChange.Fresh (pc : Program × List String) (n : Node) : WChange → Prop
  | .remove g => (guardIdx pc.1 g).isSome ∧ pc.2.contains (onKey g) = false
  | .replaceOn g items => ∃ idx, guardIdx pc.1 g = some idx ∧
      (pc.1.situations.eraseIdx idx).any (guardKey ·.guard == guardKey (joinAt ' ' g)) = false ∧
      pc.2.contains (replaceKey "on" (guardKey (joinAt ' ' g))) = false ∧ ∃ b, bodyOf n items = .ok b
  | .replaceBlock kw sig items =>
      pc.1.blocks.any (fun x => x.1 == sig.name && x.2.kind == (if kw = "block" then .block else .ladder)) = true ∧
      pc.2.contains (replaceKey kw sig.name) = false ∧ ∃ b, bodyOf n items = .ok b ∧ b.isPartial = false
  | .replaceDef name _ => pc.1.defs.any (·.1 == name) = true ∧ pc.2.contains (replaceKey "def" name) = false
  | .replaceConst name _ => pc.1.consts.any (·.1 == name) = true ∧ pc.2.contains (replaceKey "const" name) = false
  | .extend .. => True

/-- What a written `remove` or `replace` at node `n` makes of the program and
the changes read so far. -/
def WChange.read (pc : Program × List String) (n : Node) : WChange → Parse (Program × List String)
  | .remove g => .ok ({ pc.1 with situations := pc.1.situations.eraseIdx ((guardIdx pc.1 g).getD 0) },
      pc.2 ++ [onKey g])
  | .replaceOn g items => do
    let b ← bodyOf n items
    let idx := (guardIdx pc.1 g).getD 0
    pure ({ pc.1 with situations := (pc.1.situations.eraseIdx idx).insertIdx idx {
        name := s!"on {joinAt ' ' g}", items := b.items, loc := n.loc, kind := .on, cover := b.cover,
        fallback := b.fallback, isPartial := b.isPartial, domain := b.domain, trump := b.trump,
        guard := joinAt ' ' g } }, pc.2 ++ [replaceKey "on" (guardKey (joinAt ' ' g))])
  | .replaceBlock kw sig items => do
    let b ← bodyOf n items
    let kind := if kw = "block" then SetKind.block else .ladder
    let q := { pc.1 with blocks := pc.1.blocks.filter (·.1 != sig.name) }
    pure ({ q with blocks := q.blocks ++ [(sig.name,
      { name := sig.name, params := sig.params, items := b.items, loc := n.loc, kind := kind,
        cover := b.cover || kind == .ladder, domain := b.domain, trump := b.trump })] },
      pc.2 ++ [replaceKey kw sig.name])
  | .replaceDef name body =>
    let q := { pc.1 with defs := pc.1.defs.filter (·.1 != name) }
    .ok ({ q with defs := q.defs ++ [(name, joinAt ' ' body, n.loc)] }, pc.2 ++ [replaceKey "def" name])
  | .replaceConst name v =>
    let q := { pc.1 with consts := pc.1.consts.filter (·.1 != name) }
    .ok ({ q with consts := q.consts ++ [(name, v, n.loc)] }, pc.2 ++ [replaceKey "const" name])
  | .extend .. => .ok pc

/-- A written `extend` can be read at node `n`: its situation is there, and
its body reads with no `domain` or `trump`. -/
def WChange.FreshExt (p : Program) (n : Node) : WChange → Prop
  | .extend g items => (guardIdx p g).isSome ∧ ∃ b, bodyOf n items = .ok b ∧ b.domain = "" ∧ b.trump = ""
  | _ => True

/-- What a written `extend` at node `n` makes of the program read so far. -/
def WChange.readExt (p : Program) (n : Node) : WChange → Parse Program
  | .extend g items => do
    let b ← bodyOf n items
    let idx := (guardIdx p g).getD 0
    pure { p with situations := p.situations.set idx (p.situations[idx]!.extendBy b) }
  | _ => .ok p

/-- A change's first word. -/
def WChange.kw : WChange → String
  | .remove .. => "remove"
  | .extend .. => "extend"
  | _ => "replace"

theorem WChange.head (c : WChange) (hc : c.Ok) (file : String) (d n : Nat) :
    (c.tree.node file d n).head = c.kw := by
  have pr : PlainWord "replace" := ⟨by decide, by decide⟩
  have po : PlainWord "on" := ⟨by decide, by decide⟩
  cases c with
  | remove g => rw [WChange.tree, node_mk]; exact head_words _ "remove" _ (plain_kw _ _ ⟨by decide, by decide⟩
      (plain_kw _ _ po hc)) rfl
  | extend g items => rw [WChange.tree, node_mk]; exact head_words _ "extend" _ (plain_kw _ _ ⟨by decide, by decide⟩
      (plain_kw _ _ po hc.1)) rfl
  | replaceOn g items => rw [WChange.tree, node_mk]; exact head_words _ "replace" _ (plain_kw _ _ pr
      (plain_kw _ _ po hc.2.1)) rfl
  | replaceBlock kw sig items =>
    rw [WChange.tree, node_mk]
    refine head_words _ "replace" [kw, sig.text] (plain_kw _ _ pr (plain_kw _ _ ?_ (by simpa using sig.text_plain hc.2.1))) rfl
    rcases hc.1 with rfl | rfl <;> exact ⟨by decide, by decide⟩
  | replaceDef name body => rw [WChange.tree, node_mk]; exact head_words _ "replace" _ (plain_kw _ _ pr
      (plain_kw _ _ ⟨by decide, by decide⟩ hc.2)) rfl
  | replaceConst name v =>
    rw [WChange.tree, node_mk]
    refine head_words _ "replace" _ (plain_kw _ _ pr (plain_kw _ _ ⟨by decide, by decide⟩ ?_)) rfl
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hc.1
    · exact digits_plain v

/-- `changeStep` reads a written `remove` or `replace`'s node as the change. -/
theorem changeStep_written (c : WChange) (hc : c.Ok) (he : c.isExtend = false) (file : String) (d n : Nat)
    (pc : Program × List String) (hf : c.Fresh pc (c.tree.node file d n)) :
    changeStep pc (c.tree.node file d n) = c.read pc (c.tree.node file d n) := by
  have hh := c.head hc file d n
  unfold changeStep
  rw [hh]
  cases c with
  | remove g =>
    obtain ⟨idx, hidx⟩ := Option.isSome_iff_exists.mp hf.1
    simp only [WChange.kw, beq_self_eq_true, ↓reduceIte]
    rw [WChange.tree, node_mk] at hf ⊢
    rw [parseRemove_written pc.1 _ g pc.2 idx hc rfl (by rw [nodesOf]; rfl) hidx hf.2, WChange.read]
    simp only [guardIdx] at hidx ⊢
    rw [hidx]; rfl
  | extend g items => simp [WChange.isExtend] at he
  | replaceOn g items =>
    simp (config := {decide := true}) only [WChange.kw, ↓reduceIte]
    rw [WChange.tree, node_mk] at hf ⊢
    obtain ⟨idx, hidx, hnew, hch, b, hbo⟩ := hf
    have hb : BodyAt (.mk (joinAt ' ' ("replace" :: "on" :: g)) ⟨file, n⟩ (2 * d) (nodesOf file (d + 1) (n + 1)
      (items.map WItem.tree))) items := bodyAt_trees file _ _ items hc.2.2
    rw [parseReplace_on pc.1 _ g pc.2 idx items b hc.1 hc.2.1 rfl hb hbo hidx hnew hch, WChange.read, hbo]
    simp only [guardIdx] at hidx ⊢
    rw [hidx]; rfl
  | replaceBlock kw sig items =>
    simp (config := {decide := true}) only [WChange.kw, ↓reduceIte]
    rw [WChange.tree, node_mk] at hf ⊢
    obtain ⟨hex, hch, b, hbo, hpart⟩ := hf
    have hb : BodyAt (.mk (joinAt ' ' ["replace", kw, sig.text]) ⟨file, n⟩ (2 * d) (nodesOf file (d + 1) (n + 1)
      (items.map WItem.tree))) items := bodyAt_trees file _ _ items hc.2.2
    rw [parseReplace_block pc.1 _ kw sig pc.2 items b hc.1 hc.2.1 rfl hb hbo hpart hex hch, WChange.read, hbo]
    rfl
  | replaceDef name body =>
    simp (config := {decide := true}) only [WChange.kw, ↓reduceIte]
    rw [WChange.tree, node_mk] at hf ⊢
    exact parseReplace_def pc.1 _ name body pc.2 hc.1 hc.2 rfl hf.1 hf.2
  | replaceConst name v =>
    simp (config := {decide := true}) only [WChange.kw, ↓reduceIte]
    rw [WChange.tree, node_mk] at hf ⊢
    exact parseReplace_const pc.1 _ name v pc.2 hc.1 hc.2 rfl (by rw [nodesOf]; rfl) hf.1 hf.2

/-- `parseExtend` reads a written `extend`'s node as the change. -/
theorem parseExtend_tree (g : List String) (items : List WItem) (hc : (WChange.extend g items).Ok)
    (file : String) (d n : Nat) (p : Program)
    (hf : (WChange.extend g items).FreshExt p ((WChange.extend g items).tree.node file d n)) :
    parseExtend p ((WChange.extend g items).tree.node file d n) =
      (WChange.extend g items).readExt p ((WChange.extend g items).tree.node file d n) := by
  rw [WChange.tree, node_mk] at hf ⊢
  obtain ⟨hs, b, hbo, hd, ht⟩ := hf
  obtain ⟨idx, hidx⟩ := Option.isSome_iff_exists.mp hs
  have hb : BodyAt (.mk (joinAt ' ' ("extend" :: "on" :: g)) ⟨file, n⟩ (2 * d) (nodesOf file (d + 1) (n + 1)
    (items.map WItem.tree))) items := bodyAt_trees file _ _ items hc.2
  rw [parseExtend_written p _ g idx items b hc.1 rfl hidx hb hbo hd ht, WChange.readExt, hbo]
  simp only [guardIdx] at hidx ⊢
  rw [hidx]; rfl

/-- A top-level entry of a file as written: a declaration or a change. -/
inductive WEntry where
  | decl (d : WDecl)
  | change (c : WChange)

/-- An entry's written lines. -/
def WEntry.tree : WEntry → WLine
  | .decl d => d.tree
  | .change c => c.tree

/-- A written entry the reader reads as written. -/
def WEntry.Ok : WEntry → Prop
  | .decl d => d.Ok
  | .change c => c.Ok

/-- Whether an entry is read in the first pass, the second, or the last. -/
def WEntry.isDecl : WEntry → Bool
  | .decl _ => true
  | _ => false

/-- Whether an entry is a `remove` or `replace`. -/
def WEntry.isChange : WEntry → Bool
  | .change c => !c.isExtend
  | _ => false

/-- Whether an entry is an `extend`. -/
def WEntry.isExtend : WEntry → Bool
  | .change c => c.isExtend
  | _ => false

/-- The first pass's step at an entry. -/
def declStep (p : Program) (ne : Node × WEntry) : Parse Program :=
  match ne.2 with | .decl d => d.read p ne.1 | _ => .ok p

/-- What the first pass asks of an entry. -/
def declFresh (p : Program) (ne : Node × WEntry) : Prop :=
  match ne.2 with | .decl d => d.Fresh p ne.1 | _ => True

/-- The second pass's step at an entry. -/
def changeRead (pc : Program × List String) (ne : Node × WEntry) : Parse (Program × List String) :=
  match ne.2 with | .change c => c.read pc ne.1 | _ => .ok pc

/-- What the second pass asks of an entry. -/
def changeFresh (pc : Program × List String) (ne : Node × WEntry) : Prop :=
  match ne.2 with | .change c => c.Fresh pc ne.1 | _ => True

/-- The last pass's step at an entry. -/
def extendRead (p : Program) (ne : Node × WEntry) : Parse Program :=
  match ne.2 with | .change c => c.readExt p ne.1 | _ => .ok p

/-- What the last pass asks of an entry. -/
def extendFresh (p : Program) (ne : Node × WEntry) : Prop :=
  match ne.2 with | .change c => c.FreshExt p ne.1 | _ => True

/-- Each step of a fold can be read, from state `s`. -/
def Chain {σ α : Type} (fresh : σ → α → Prop) (step : σ → α → Parse σ) : σ → List α → Prop
  | _, [] => True
  | s, a :: r => fresh s a ∧ ∀ s', step s a = .ok s' → Chain fresh step s' r

theorem chain_fold {σ α β : Type} (l : List (β × α)) (F : σ → β → Parse σ) (fresh : σ → β × α → Prop)
    (step : σ → β × α → Parse σ) (hF : ∀ x ∈ l, ∀ s, fresh s x → F s x.1 = step s x) (s : σ)
    (h : Chain fresh step s l) : (l.map Prod.fst).foldlM F s = l.foldlM step s := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := h
    rw [List.map_cons, List.foldlM_cons, List.foldlM_cons, hF x (by simp) s h1]
    cases hs : step s x with
    | error e => rfl
    | ok s' => exact ih (fun y hy => hF y (List.mem_cons_of_mem _ hy)) s' (h2 s' hs)

theorem filter_nodes (file : String) (es : List WEntry) (cN : Node → Bool) (cE : WEntry → Bool)
    (h : ∀ e ∈ es, ∀ m, cN (e.tree.node file 0 m) = cE e) (k : Nat) :
    (nodesOf file 0 k (es.map WEntry.tree)).filter cN =
      (((nodesOf file 0 k (es.map WEntry.tree)).zip es).filter (fun ne => cE ne.2)).map Prod.fst := by
  induction es generalizing k with
  | nil => rw [List.map_nil, nodesOf]; rfl
  | cons e es ih =>
    rw [List.map_cons, nodesOf_cons, List.zip_cons_cons, List.filter_cons, List.filter_cons,
      h e (by simp) k, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    cases cE e <;> rfl

theorem mem_zip_nodes (file : String) (es : List WEntry) (k : Nat) (x : Node × WEntry)
    (hx : x ∈ (nodesOf file 0 k (es.map WEntry.tree)).zip es) : x.2 ∈ es ∧ ∃ m, x.1 = x.2.tree.node file 0 m := by
  induction es generalizing k with
  | nil => rw [List.map_nil, nodesOf] at hx; simp at hx
  | cons e es ih =>
    rw [List.map_cons, nodesOf_cons, List.zip_cons_cons] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨by simp, k, rfl⟩
    · obtain ⟨h1, h2⟩ := ih _ hx
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩

theorem entry_head (e : WEntry) (he : e.Ok) (file : String) (m : Nat) :
    isDeclLine (e.tree.node file 0 m) = e.isDecl ∧ isChangeLine (e.tree.node file 0 m) = e.isChange ∧
      ((e.tree.node file 0 m).head == "extend") = e.isExtend := by
  cases e with
  | decl d =>
    simp only [WEntry.tree, isDeclLine, isChangeLine, WEntry.isDecl, WEntry.isChange, WEntry.isExtend,
      d.head he file 0 m]
    obtain ⟨h1, h2, h3⟩ := d.kw_plain he
    simp [h1, h2, h3]
  | change c =>
    simp only [WEntry.tree, isDeclLine, isChangeLine, WEntry.isDecl, WEntry.isChange, WEntry.isExtend,
      c.head he file 0 m]
    cases c <;> simp (config := {decide := true}) [WChange.kw, WChange.isExtend]

/-- A written file of declarations and changes reads in three passes: each
declaration in turn, then each `remove` and `replace`, then each `extend`,
each read as written when it can be (`Chain`). -/
theorem parseProgram_entries (file : String) (es : List WEntry) (hok : ∀ e ∈ es, e.Ok)
    (hl : allOk (es.map WEntry.tree)) (base : Program) :
    let ne := (nodesOf file 0 1 (es.map WEntry.tree)).zip es
    Chain declFresh declStep base (ne.filter (·.2.isDecl)) →
    (∀ p, (ne.filter (·.2.isDecl)).foldlM declStep base = .ok p →
      Chain changeFresh changeRead (p, []) (ne.filter (·.2.isChange))) →
    (∀ p pc, (ne.filter (·.2.isDecl)).foldlM declStep base = .ok p →
      (ne.filter (·.2.isChange)).foldlM changeRead (p, []) = .ok pc →
      Chain extendFresh extendRead pc.1 (ne.filter (·.2.isExtend))) →
    parseProgram [readNodes (joinAt '\n' (linesOf 0 (es.map WEntry.tree))) file] base = (do
      let p ← (ne.filter (·.2.isDecl)).foldlM declStep base
      let pc ← (ne.filter (·.2.isChange)).foldlM changeRead (p, [])
      (ne.filter (·.2.isExtend)).foldlM extendRead pc.1) := by
  intro ne h1 h2 h3
  have mem := fun x (hx : x ∈ ne) => mem_zip_nodes file es 1 x hx
  rw [readNodes_lines file _ hl, parseProgram_passes, List.flatten_singleton,
    filter_nodes file es isDeclLine WEntry.isDecl (fun e he m => (entry_head e (hok e he) file m).1) 1,
    filter_nodes file es isChangeLine WEntry.isChange (fun e he m => (entry_head e (hok e he) file m).2.1) 1,
    filter_nodes file es (·.head == "extend") WEntry.isExtend (fun e he m => (entry_head e (hok e he) file m).2.2) 1]
  rw [chain_fold _ parseDecl declFresh declStep (fun x hx s hf => by
      obtain ⟨hxm, hd⟩ := List.mem_filter.mp hx
      obtain ⟨he, m, hm⟩ := mem x hxm
      rcases x with ⟨n, e⟩
      cases e with
      | decl d =>
        simp only at hm; subst hm
        exact parseDecl_written d (hok _ he) file 0 m s hf
      | change c => simp [WEntry.isDecl] at hd) base h1]
  cases hp : (ne.filter (·.2.isDecl)).foldlM declStep base with
  | error e => rfl
  | ok p =>
    simp only [bind, Except.bind]
    rw [chain_fold _ changeStep changeFresh changeRead (fun x hx s hf => by
        obtain ⟨hxm, hd⟩ := List.mem_filter.mp hx
        obtain ⟨he, m, hm⟩ := mem x hxm
        rcases x with ⟨n, e⟩
        cases e with
        | change c =>
          simp only at hm; subst hm
          have hne : c.isExtend = false := by simpa [WEntry.isChange] using hd
          exact changeStep_written c (hok _ he) hne file 0 m s hf
        | decl d => simp [WEntry.isChange] at hd) (p, []) (h2 p hp)]
    cases hpc : (ne.filter (·.2.isChange)).foldlM changeRead (p, []) with
    | error e => rfl
    | ok pc =>
      simp only
      rw [chain_fold _ parseExtend extendFresh extendRead (fun x hx s hf => by
          obtain ⟨hxm, hd⟩ := List.mem_filter.mp hx
          obtain ⟨he, m, hm⟩ := mem x hxm
          rcases x with ⟨n, e⟩
          cases e with
          | change c =>
            simp only at hm; subst hm
            cases c with
            | extend g items => exact parseExtend_tree g items (hok _ he) file 0 m s hf
            | _ => simp [WEntry.isExtend, WChange.isExtend] at hd
          | decl d => simp [WEntry.isExtend] at hd) pc.1 (h3 p pc hp hpc)]

end Bid.Surface
