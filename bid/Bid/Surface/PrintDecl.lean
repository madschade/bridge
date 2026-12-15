import Bid.Surface.PrintLines

/-!
Call rules as written, and read back. `WRule` is a call rule as its lines say
it: a first line of its pattern, its constraint's words and perhaps a tag
(`@weak-two`), and an attribute line beneath for each attribute, a word and
its value. Proved: `nextKeyword` finds no attribute word among words that are
none (`nextKeyword_none`) and finds an attribute word that starts a line at
the start (`nextKeyword_attr`); so `splitInline` reads a first line as having
no attributes and an attribute line as its word and value; so
`parseCallRule` reads a written rule as its pattern, constraint and tag with
each attribute applied in turn (`parseCallRule_written`).

Declarations as written, and read back: `WItem` is a rule-set line (a
setting, a `use`, a call rule), `WSig` a block's signature, `WInv` an
invocation, `WField` a line beneath `system`, `gapLine` a `condition` or
`class` line, its body two or more spaces after its header. Proved:
`parseBody` reads written rule-set lines as each applied in turn
(`parseBody_written`); `parseSignature` and `parseInvocation`
read written signatures and invocations as themselves; `parseDecl` reads a
written `system`, `import`, `def`, `const`, `block`, `ladder`, `open`, `on`,
`condition` and `class` as that declaration (`parseDecl_on` and the rest);
with no `replace`, `remove` or `extend`, `parseProgram` reads each
declaration in turn (`parseProgram_plain`). `remove on`, `extend on` and
`replace` of an `on`, `block`, `ladder`, `def` or `const` read as that change
(`parseRemove_written`, `parseExtend_written`, `parseReplace_on` and the
rest); `parseProgram` reads in three passes, the declarations, then each
`remove` and `replace`, then each `extend` (`parseProgram_passes`).
-/

namespace Bid.Surface

theorem cutOn_prefix (sep rest : List Char) (hs : sep ≠ []) :
    cutOn sep (sep ++ rest) = [] :: cutOn sep rest := by
  rw [cutOn.eq_def]; simp [hs]

theorem cutOn_noInfix (sep : List Char) (hs : sep ≠ []) : ∀ cs, ¬ sep <:+: cs → cutOn sep cs = [cs] := by
  intro cs
  induction cs with
  | nil =>
    intro h
    rw [cutOn.eq_def]
    have : ¬ sep <+: [] := fun hp => h hp.isInfix
    simp [hs, this]
  | cons c rest ih =>
    intro h
    have hp : ¬ sep <+: c :: rest := fun hp => h hp.isInfix
    have hr : ¬ sep <:+: rest := fun hi => h (hi.trans (List.suffix_cons c rest).isInfix)
    rw [cutOn.eq_def]
    simp only [hs, dite_false, hp, ite_false]
    rw [ih hr]

theorem cutOn_head (sep : List Char) (hs : sep ≠ []) (c : Char) (rest : List Char) (hp : ¬ sep <+: c :: rest) :
    ∃ p ps, cutOn sep (c :: rest) = (c :: p) :: ps := by
  rw [cutOn.eq_def]
  simp only [hs, dite_false, hp, ite_false]
  rcases cutOn sep rest with _ | ⟨p, ps⟩
  · exact ⟨[], [], rfl⟩
  · exact ⟨p, ps, rfl⟩

/-- Words each followed by a space. -/
def spaced (ws : List (List Char)) : List Char := ws.flatMap (· ++ [' '])

theorem prefix_word {k w R : List Char} (hk : ' ' ∉ k) (hw : ' ' ∉ w) (h : (k ++ [' ']) <+: (w ++ ' ' :: R)) :
    k = w := by
  induction k generalizing w with
  | nil =>
    rcases w with _ | ⟨b, w'⟩
    · rfl
    · simp only [List.nil_append, List.cons_append, List.cons_prefix_cons] at h
      exact absurd (h.1 ▸ List.mem_cons_self) hw
  | cons a k' ih =>
    rcases w with _ | ⟨b, w'⟩
    · simp only [List.cons_append, List.nil_append, List.cons_prefix_cons] at h
      exact absurd (h.1 ▸ List.mem_cons_self) hk
    · simp only [List.cons_append, List.cons_prefix_cons] at h
      rw [h.1, ih (fun m => hk (List.mem_cons_of_mem _ m)) (fun m => hw (List.mem_cons_of_mem _ m)) h.2]

theorem infix_skip_word {q w X : List Char} (hw : ' ' ∉ w) (h : (' ' :: q) <:+: (w ++ X)) : (' ' :: q) <:+: X := by
  induction w with
  | nil => simpa using h
  | cons c w' ih =>
    rw [List.cons_append, List.infix_cons_iff] at h
    rcases h with h | h
    · simp only [List.cons_prefix_cons] at h
      exact absurd (h.1 ▸ List.mem_cons_self) hw
    · exact ih (fun m => hw (List.mem_cons_of_mem _ m)) h

/-- A spaced word `" k "` is in space-led spaced words only if `k` is one. -/
theorem infix_spaced (k : List Char) (hk : ' ' ∉ k) :
    ∀ ws : List (List Char), (∀ w ∈ ws, ' ' ∉ w) → (' ' :: k ++ [' ']) <:+: (' ' :: spaced ws) → k ∈ ws := by
  intro ws
  induction ws with
  | nil =>
    intro _ h
    have := h.length_le
    simp [spaced] at this
  | cons w ws ih =>
    intro hws h
    simp only [spaced, List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append] at h
    rw [List.infix_cons_iff] at h
    rcases h with h | h
    · simp only [List.cons_prefix_cons, true_and] at h
      exact (prefix_word hk (hws w (by simp)) h) ▸ List.mem_cons_self
    · have h2 := infix_skip_word (hws w (by simp)) (by simpa using h)
      exact List.mem_cons_of_mem _ (ih (fun x hx => hws x (List.mem_cons_of_mem _ hx)) (by simpa [spaced] using h2))

/-- One step of `nextKeyword`: where attribute word `k` first stands in
`padded`, if earlier than the best so far. -/
def kwStep (padded : String) (best : Option (Nat × String)) (kp : String × Bool) : Option (Nat × String) :=
  match splitOnStr padded (" " ++ kp.1 ++ " ") with
  | first :: _ :: _ =>
    match best with
    | some (j, _) => if first.length < j then some (first.length, kp.1) else best
    | none => some (first.length, kp.1)
  | _ => best

theorem nextKeyword_eq (text : String) :
    nextKeyword text = attributeWords.foldl (kwStep (" " ++ text ++ " ")) none := rfl

/-- Whether `w` is an attribute word. -/
def isAttr (w : String) : Bool := (attributeWords.map (·.1)).contains w

theorem attr_facts : ∀ kp ∈ attributeWords, kp.1.toList ≠ [] ∧ ' ' ∉ kp.1.toList := by decide +kernel

theorem attr_nodup : (attributeWords.map (·.1)).Nodup := by decide +kernel

theorem foldl_inv {α β : Type} (P : α → Prop) (f : α → β → α) (l : List β) (h : ∀ x ∈ l, ∀ b, P b → P (f b x))
    (b : α) (hb : P b) : P (l.foldl f b) := by
  induction l generalizing b with
  | nil => exact hb
  | cons x l ih => exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _ (h x (by simp) b hb)

theorem sep_toList (k : String) : (" " ++ k ++ " ").toList = ' ' :: k.toList ++ [' '] := by simp

theorem spaced_joinAt (ws : List String) (_hne : ws ≠ []) :
    (" " ++ joinAt ' ' ws ++ " ").toList = ' ' :: spaced (ws.map String.toList) := by
  simp only [String.toList_append, joinAt, String.toList_ofList]
  show ' ' :: ([' '].intercalate (ws.map String.toList) ++ [' ']) = ' ' :: spaced (ws.map String.toList)
  congr 1
  induction ws with
  | nil => exact absurd rfl _hne
  | cons w ws ih =>
    cases ws with
    | nil => simp [spaced]
    | cons w2 ws' =>
      rw [List.map_cons, List.map_cons, List.intercalate_cons_cons, List.append_assoc, ← List.map_cons,
        ih (by simp)]
      simp [spaced]

/-- Words none of which is an attribute word hold none. -/
theorem nextKeyword_none (ws : List String) (hw : ∀ w ∈ ws, ' ' ∉ w.toList ∧ isAttr w = false) :
    nextKeyword (joinAt ' ' ws) = none := by
  rw [nextKeyword_eq]
  apply foldl_inv (· = none) _ _ _ none rfl
  intro kp hkp b hb
  subst hb
  obtain ⟨kne, ksp⟩ := attr_facts kp hkp
  have hsep : (" " ++ kp.1 ++ " ").toList ≠ [] := by simp
  have hno : ¬ (" " ++ kp.1 ++ " ").toList <:+: (" " ++ joinAt ' ' ws ++ " ").toList := by
    intro h
    rcases ws with _ | ⟨w, ws'⟩
    · have := h.length_le
      simp [joinAt] at this
      have : kp.1.toList.length ≠ 0 := by simpa using kne
      simp_all
    · rw [spaced_joinAt _ (by simp), sep_toList] at h
      have hm := infix_spaced kp.1.toList ksp _ (by
        intro x hx; simp only [List.mem_map] at hx; obtain ⟨y, hy, rfl⟩ := hx; exact (hw y hy).1) h
      simp only [List.mem_map] at hm
      obtain ⟨y, hy, hyk⟩ := hm
      have := (hw y hy).2
      rw [String.toList_inj.mp hyk] at this
      have : isAttr kp.1 = true := by
        simp only [isAttr, List.contains_iff_mem, List.mem_map]
        exact ⟨kp, hkp, rfl⟩
      simp_all
  simp only [kwStep, splitOnStr, cutOn_noInfix _ hsep _ hno, List.map_cons, List.map_nil]

theorem cutOn_ne_nil (sep cs : List Char) : cutOn sep cs ≠ [] := by
  rw [cutOn.eq_def]
  split
  · simp
  · split
    · simp
    · split
      · simp
      · split <;> simp

theorem kwStep_keep (padded : String) (kp : String × Bool) (b : Option (Nat × String))
    (h : ∀ first rest, splitOnStr padded (" " ++ kp.1 ++ " ") = first :: rest → rest ≠ [] →
      ∃ j k, b = some (j, k) ∧ j ≤ first.length) :
    kwStep padded b kp = b := by
  unfold kwStep
  rcases hs : splitOnStr padded (" " ++ kp.1 ++ " ") with _ | ⟨first, _ | ⟨x, more⟩⟩
  · rfl
  · rfl
  · obtain ⟨j, k, rfl, hj⟩ := h first (x :: more) hs (by simp)
    simp [show ¬ first.length < j by omega]

/-- In text that starts with attribute word `kw` and a space, or is `kw`,
`nextKeyword` finds `kw` at the start. -/
theorem nextKeyword_attr (text kw : String) (hkw : isAttr kw = true) (R : List Char)
    (ht : (" " ++ text ++ " ").toList = ' ' :: (kw.toList ++ ' ' :: R)) :
    nextKeyword text = some (0, kw) := by
  have hmem : ∃ p, (kw, p) ∈ attributeWords := by
    simp only [isAttr, List.contains_iff_mem, List.mem_map] at hkw
    obtain ⟨⟨k, p⟩, hm, rfl⟩ := hkw
    exact ⟨p, hm⟩
  obtain ⟨p, hm⟩ := hmem
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hm
  have hnd := attr_nodup
  rw [hsplit, List.map_append, List.map_cons, List.nodup_append] at hnd
  have hpre : ∀ x ∈ pre, x.1 ≠ kw := by
    intro x hx e
    exact hnd.2.2 x.1 (List.mem_map_of_mem hx) kw (by simp) e
  have kfacts := attr_facts (kw, p) hm
  rw [nextKeyword_eq, hsplit, List.foldl_append, List.foldl_cons]
  -- before `kw`: nothing found, or found later than the start
  have h1 := foldl_inv (fun b => b = none ∨ ∃ i k, b = some (i, k) ∧ 0 < i) (kwStep (" " ++ text ++ " ")) pre
    (by
      intro x hx b hb
      obtain ⟨kne, ksp⟩ := attr_facts x (by rw [hsplit]; simp [hx])
      have hnp : ¬ (" " ++ x.1 ++ " ").toList <+: (" " ++ text ++ " ").toList := by
        rw [ht, sep_toList]
        intro hp
        simp only [List.cons_append, List.cons_prefix_cons, true_and] at hp
        exact hpre x hx (String.toList_inj.mp (prefix_word ksp kfacts.2 hp))
      rw [ht] at hnp
      obtain ⟨q, qs, hq⟩ := cutOn_head (" " ++ x.1 ++ " ").toList (by simp) ' ' _ hnp
      unfold kwStep
      simp only [splitOnStr, ht, hq, List.map_cons]
      rcases qs with _ | ⟨y, ys⟩
      · exact hb
      · simp only [List.map_cons]
        have hl : 0 < (String.ofList (' ' :: q)).length := by
          rw [String.length_ofList]; simp
        rcases hb with rfl | ⟨i, k, rfl, hi⟩
        · exact .inr ⟨_, x.1, rfl, hl⟩
        · by_cases hlt : (String.ofList (' ' :: q)).length < i
          · exact .inr ⟨_, x.1, by simp only [hlt, ite_true], hl⟩
          · exact .inr ⟨i, k, by simp only [hlt, ite_false], hi⟩)
    none (.inl rfl)
  -- at `kw`: found at the start
  have h2 : kwStep (" " ++ text ++ " ") (pre.foldl (kwStep (" " ++ text ++ " ")) none) (kw, p) = some (0, kw) := by
    generalize pre.foldl (kwStep (" " ++ text ++ " ")) none = b at h1 ⊢
    unfold kwStep
    have e : (" " ++ text ++ " ").toList = (" " ++ kw ++ " ").toList ++ R := by rw [ht, sep_toList]; simp
    obtain ⟨y, ys, hy⟩ : ∃ y ys, cutOn (" " ++ kw ++ " ").toList R = y :: ys := by
      rcases h : cutOn (" " ++ kw ++ " ").toList R with _ | ⟨y, ys⟩
      · exact absurd h (cutOn_ne_nil _ _)
      · exact ⟨y, ys, rfl⟩
    simp only [splitOnStr, e, cutOn_prefix (" " ++ kw ++ " ").toList R (by simp), hy, List.map_cons]
    rcases h1 with rfl | ⟨i, k, rfl, hi⟩ <;> simp_all
  rw [h2]
  -- after `kw`: kept
  exact foldl_inv (· = some (0, kw)) (kwStep (" " ++ text ++ " ")) post
    (fun x _ b hb => by
      subst hb
      exact kwStep_keep _ x _ (fun first rest _ _ => ⟨0, kw, rfl, Nat.zero_le _⟩))
    _ rfl

theorem splitInline_plain (ws : List String) (hw : ∀ w ∈ ws, ' ' ∉ w.toList ∧ isAttr w = false) :
    splitInline (joinAt ' ' ws) = (joinAt ' ' ws, []) := by
  unfold splitInline
  rw [nextKeyword_none ws hw]

theorem plain_noSpace {w : String} (h : PlainWord w) : ' ' ∉ w.toList := fun m => by
  have := h.2 ' ' m; revert this; decide

theorem trim_joinAt_plain (ws : List String) (h : ∀ w ∈ ws, PlainWord w) :
    trim (joinAt ' ' ws) = joinAt ' ' ws := by
  rcases ws with _ | ⟨w, ws'⟩
  · rfl
  · exact trim_joinAt _ (by simp) h

theorem attr_plain : ∀ kp ∈ attributeWords, kp.1.toList ≠ [] ∧ ∀ c ∈ kp.1.toList, c.isWhitespace = false := by
  decide +kernel

theorem isAttr_plain {w : String} (h : isAttr w = true) : PlainWord w := by
  simp only [isAttr, List.contains_iff_mem, List.mem_map] at h
  obtain ⟨kp, hm, rfl⟩ := h
  exact attr_plain kp hm

theorem joinAt_cons_toList (w : String) (vs : List String) (hv : vs ≠ []) :
    (joinAt ' ' (w :: vs)).toList = w.toList ++ ' ' :: (joinAt ' ' vs).toList := by
  rcases vs with _ | ⟨v, vs'⟩
  · exact absurd rfl hv
  · simp [joinAt, List.intercalate_cons_cons]

/-- An attribute line, `word value…`, splits into the word and its value,
when a value that is not prose holds no attribute word. -/
theorem splitInline_attr (kw : String) (hkw : isAttr kw = true) (vs : List String) (hv : ∀ v ∈ vs, PlainWord v)
    (hnp : isProse kw = false → ∀ v ∈ vs, isAttr v = false) :
    splitInline (joinAt ' ' (kw :: vs)) = ("", [(kw, joinAt ' ' vs)]) := by
  have hbuf : String.ofList ((joinAt ' ' (kw :: vs)).toList.drop (0 + kw.length + 1)) = joinAt ' ' vs := by
    have hl : (kw.toList ++ [' ']).length = 0 + kw.length + 1 := by simp [String.length_toList]
    rcases vs with _ | ⟨v, vs'⟩
    · simp only [joinAt, List.map_cons, List.map_nil, List.intercalate_singleton, String.toList_ofList]
      rw [List.drop_of_length_le (by simp [String.length_toList])]
      rfl
    · rw [joinAt_cons_toList _ _ (by simp), show kw.toList ++ ' ' :: (joinAt ' ' (v :: vs')).toList =
        (kw.toList ++ [' ']) ++ (joinAt ' ' (v :: vs')).toList by simp, ← hl, List.drop_left]
      simp
  have hpad : ∃ R, (" " ++ joinAt ' ' (kw :: vs) ++ " ").toList = ' ' :: (kw.toList ++ ' ' :: R) := by
    rcases vs with _ | ⟨v, vs'⟩
    · exact ⟨[], by simp [joinAt]⟩
    · refine ⟨(joinAt ' ' (v :: vs')).toList ++ [' '], ?_⟩
      rw [String.toList_append, String.toList_append, joinAt_cons_toList _ _ (by simp)]
      simp
  obtain ⟨R, hR⟩ := hpad
  unfold splitInline
  rw [nextKeyword_attr _ kw hkw R hR]
  simp only [List.take_zero, String.ofList_nil]
  rw [hbuf]
  have htrim := trim_joinAt_plain vs hv
  rw [splitInline.go]
  by_cases hp : isProse kw = true
  · simp [hp, htrim]
    rfl
  · have hp' : isProse kw = false := by simpa using hp
    rcases vs with _ | ⟨v, vs'⟩
    · simp [joinAt]
      rfl
    · have hne : (joinAt ' ' (v :: vs')).isEmpty = false := by
        rw [Bool.eq_false_iff]; intro h; rw [String.isEmpty_iff] at h
        have := congrArg String.toList h
        rcases vs' with _ | ⟨v2, vs2⟩
        · simp [joinAt] at this; exact (hv v (by simp)).1 (by simp [this])
        · rw [joinAt_cons_toList _ _ (by simp)] at this
          simp at this
      have hnone := nextKeyword_none (v :: vs') (fun w hw => ⟨plain_noSpace (hv w hw), hnp hp' w hw⟩)
      simp only [hp', hne, Bool.or_false, Bool.false_eq_true, ite_false, hnone, List.nil_append, htrim]
      rfl

theorem intercalate_space (ws : List String) : " ".intercalate ws = joinAt ' ' ws := by
  apply String.toList_inj.mp
  simp [joinAt]

/-- A call rule as written: its call pattern, its constraint's words, perhaps
a tag (`@weak-two`), and its attribute lines, each a word and its value's
words. -/
structure WRule where
  pattern : String
  needs : List String
  tag : Option String
  attrs : List (String × List String)

/-- A call rule's first line's words. -/
def WRule.headWords (w : WRule) : List String := w.pattern :: w.needs ++ (w.tag.map ("@" ++ ·)).toList

/-- An attribute line: the word, then its value. -/
def attrText (a : String × List String) : String := joinAt ' ' (a.1 :: a.2)

/-- What a written call rule reads as before its attributes: its pattern,
constraint, place and tag. -/
def WRule.base (w : WRule) (loc : Loc) : CallRule :=
  { pattern := w.pattern, needs := joinAt ' ' w.needs, loc, tag := w.tag.getD "" }

/-- An attribute line the reader reads as written: an attribute word, value
words, and no attribute word in a value that is not prose. -/
def AttrOk (a : String × List String) : Prop :=
  isAttr a.1 = true ∧ (∀ v ∈ a.2, PlainWord v) ∧ (isProse a.1 = false → ∀ v ∈ a.2, isAttr v = false)

/-- A written call rule the reader reads as written: one-word pattern;
constraint words, none an attribute word, the last not ending in `,` nor,
without a tag, starting with `@`; a tag without whitespace; attribute lines
read as written. -/
def WRule.Ok (w : WRule) : Prop :=
  PlainWord w.pattern ∧ (∀ x ∈ w.needs, PlainWord x ∧ isAttr x = false) ∧
  (∀ x, w.needs.getLast? = some x → x.toList.getLast? ≠ some ',') ∧
  (w.tag = none → ∀ x, w.needs.getLast? = some x → x.toList.head? ≠ some '@') ∧
  (∀ t, w.tag = some t → ∀ c ∈ t.toList, c.isWhitespace = false) ∧
  ∀ a ∈ w.attrs, AttrOk a

theorem forIn_children (cs : List Node) (as : List (String × List String))
    (hmap : cs.map Node.text = as.map attrText) (hok : ∀ a ∈ as, AttrOk a)
    (F : Node → CallRule → Parse (ForInStep CallRule))
    (hF : ∀ c a, c.text = attrText a → AttrOk a → ∀ r,
      F c r = (do let r' ← applyAttribute r a.1 (joinAt ' ' a.2) c.loc; pure (ForInStep.yield r')))
    (r : CallRule) :
    forIn cs r F = (cs.zip as).foldlM (fun r ca => applyAttribute r ca.2.1 (joinAt ' ' ca.2.2) ca.1.loc) r := by
  induction cs generalizing as r with
  | nil => rfl
  | cons c cs ih =>
    rcases as with _ | ⟨a, as⟩
    · simp at hmap
    · simp only [List.map_cons, List.cons.injEq] at hmap
      rw [List.forIn_cons, hF c a hmap.1 (hok a (by simp)) r, List.zip_cons_cons, List.foldlM_cons]
      cases applyAttribute r a.1 (joinAt ' ' a.2) c.loc with
      | error e => rfl
      | ok r' =>
        simp only [bind, Except.bind, pure, Except.pure]
        exact ih as hmap.2 (fun x hx => hok x (List.mem_cons_of_mem _ hx)) r'

theorem words_joinAt_plain (ws : List String) (h : ∀ w ∈ ws, PlainWord w) : words (joinAt ' ' ws) = ws := by
  rcases ws with _ | ⟨w, ws'⟩
  · rfl
  · exact words_joinAt _ (by simp) h

theorem startsWith_at (s : String) (h : s.toList.head? ≠ some '@') : s.startsWith "@" = false := by
  rw [Bool.eq_false_iff]
  intro hs
  simp at hs
  obtain ⟨t, ht⟩ := hs
  rw [← ht] at h
  simp at h

theorem joinAt_getLast (ws : List String) (h : ∀ w ∈ ws, PlainWord w) :
    (joinAt ' ' ws).toList.getLast? = ws.getLast?.bind (·.toList.getLast?) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    cases ws with
    | nil => simp [joinAt]
    | cons w2 ws' =>
      have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      rw [joinAt_cons_toList _ _ (by simp), show w.toList ++ ' ' :: (joinAt ' ' (w2 :: ws')).toList =
        (w.toList ++ [' ']) ++ (joinAt ' ' (w2 :: ws')).toList by simp, List.getLast?_append, ih']
      have hne : (w2 :: ws').getLast?.bind (·.toList.getLast?) ≠ none := by
        rw [List.getLast?_eq_some_getLast (by simp)]
        simp only [Option.bind_some, ne_eq, List.getLast?_eq_none_iff]
        exact (h _ (List.mem_cons_of_mem _ (List.getLast_mem _))).1
      rcases hb : (w2 :: ws').getLast?.bind (·.toList.getLast?) with _ | c
      · exact absurd hb hne
      · simp [List.getLast?_cons_cons]; exact hb.symm

theorem constraint_trim (ws : List String) (h : ∀ x ∈ ws, PlainWord x)
    (hl' : ∀ x, ws.getLast? = some x → x.toList.getLast? ≠ some ',') :
    trim (String.ofList (List.dropWhile (fun x => x == ',') (trim (joinAt ' ' ws)).toList.reverse).reverse) =
      joinAt ' ' ws := by
  rw [trim_joinAt_plain ws h]
  have : List.dropWhile (fun x => x == ',') (joinAt ' ' ws).toList.reverse = (joinAt ' ' ws).toList.reverse := by
    rcases hr : (joinAt ' ' ws).toList.reverse with _ | ⟨c, cs⟩
    · rfl
    · have hc : (joinAt ' ' ws).toList.getLast? = some c := by rw [← List.head?_reverse, hr]; rfl
      rw [joinAt_getLast ws h] at hc
      rcases hl : ws.getLast? with _ | x
      · rw [hl] at hc; simp at hc
      · rw [hl] at hc
        simp only [Option.bind_some] at hc
        have hc' : c ≠ ',' := fun e => hl' x hl (e ▸ hc)
        have : (c == ',') = false := by simpa using hc'
        simp [List.dropWhile, this]
  rw [this]; simp [trim_joinAt_plain ws h]

/-- The reader reads a written call rule, its first line and its attribute
lines beneath, as its pattern, constraint and tag with each attribute line
applied in turn. -/
theorem parseCallRule_written (w : WRule) (hw : w.Ok) (n : Node) (hn : n.text = joinAt ' ' w.headWords)
    (hc : n.children.map Node.text = w.attrs.map attrText) :
    parseCallRule n = (n.children.zip w.attrs).foldlM
      (fun r ca => applyAttribute r ca.2.1 (joinAt ' ' ca.2.2) ca.1.loc) (w.base n.loc) := by
  obtain ⟨hp, hneeds, hlast, hat, htag, hattrs⟩ := hw
  have hrest : ∀ x ∈ w.needs ++ (w.tag.map ("@" ++ ·)).toList, PlainWord x := by
    intro x hx
    simp only [List.mem_append, Option.mem_toList, Option.map_eq_some_iff] at hx
    rcases hx with hx | ⟨t, ht, rfl⟩
    · exact (hneeds x hx).1
    · refine ⟨by simp, fun c hc => ?_⟩
      simp only [String.toList_append, List.mem_append] at hc
      rcases hc with hc | hc
      · simp at hc; subst hc; decide
      · exact htag t ht c hc
  have hsplit : splitAt ' ' n.text = w.pattern :: (w.needs ++ (w.tag.map ("@" ++ ·)).toList) := by
    rw [hn, WRule.headWords]
    exact splitAt_joinAt ' ' _ (by simp) (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact plain_noSpace hp
      · exact plain_noSpace (hrest x hx))
  unfold parseCallRule
  simp only [hsplit, intercalate_space, trim_joinAt_plain _ hrest, words_joinAt_plain _ hrest]
  have hneedsP : ∀ x ∈ w.needs, PlainWord x := fun x hx => (hneeds x hx).1
  have hlastx : ∀ x, (w.needs ++ (w.tag.map ("@" ++ ·)).toList).getLast? = some x →
      (x.startsWith "@" = true ↔ w.tag.isSome) := by
    intro x hx
    rcases ht : w.tag with _ | t
    · simp only [ht, Option.map_none, Option.toList_none, List.append_nil] at hx
      simp [startsWith_at x (hat ht x hx)]
    · simp only [ht, Option.map_some, Option.toList_some, List.getLast?_append, List.getLast?_singleton,
        Option.some_or] at hx
      cases hx; simp
  split
  · rename_i x hx
    split
    · rename_i hs
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp ((hlastx x hx).mp hs)
      have e : (String.ofList (List.drop 1 x.toList), joinAt ' ' (w.needs ++ (w.tag.map ("@" ++ ·)).toList).dropLast) =
          (w.tag.getD "", joinAt ' ' w.needs) := by
        simp only [ht, Option.map_some, Option.toList_some, List.getLast?_append, List.getLast?_singleton,
          Option.some_or] at hx ⊢
        cases hx; simp
      rw [e]
      simp only [splitInline_plain w.needs (fun x hx => ⟨plain_noSpace (hneeds x hx).1, (hneeds x hx).2⟩),
        constraint_trim w.needs hneedsP hlast, List.forIn_nil, pure_bind]
      rw [forIn_children n.children w.attrs hc hattrs _ (by
        intro c a hct hok r
        rw [hct, attrText, splitInline_attr a.1 hok.1 a.2 hok.2.1 hok.2.2]
        simp [trim]), bind_pure]
      rfl
    · rename_i hs
      have ht : w.tag = none := by
        rcases h : w.tag with _ | t
        · rfl
        · exact absurd ((hlastx x hx).mpr (by simp [h])) hs
      have e : ("", joinAt ' ' (w.needs ++ (w.tag.map ("@" ++ ·)).toList)) = (w.tag.getD "", joinAt ' ' w.needs) := by
        simp [ht]
      rw [e]
      simp only [splitInline_plain w.needs (fun x hx => ⟨plain_noSpace (hneeds x hx).1, (hneeds x hx).2⟩),
        constraint_trim w.needs hneedsP hlast, List.forIn_nil, pure_bind]
      rw [forIn_children n.children w.attrs hc hattrs _ (by
        intro c a hct hok r
        rw [hct, attrText, splitInline_attr a.1 hok.1 a.2 hok.2.1 hok.2.2]
        simp [trim]), bind_pure]
      rfl
  · rename_i hx
    have ht : w.tag = none := by
      rcases h : w.tag with _ | t
      · rfl
      · simp [h] at hx
    have e : ("", joinAt ' ' (w.needs ++ (w.tag.map ("@" ++ ·)).toList)) = (w.tag.getD "", joinAt ' ' w.needs) := by
      simp [ht]
    rw [e]
    simp only [splitInline_plain w.needs (fun x hx => ⟨plain_noSpace (hneeds x hx).1, (hneeds x hx).2⟩),
      constraint_trim w.needs hneedsP hlast, List.forIn_nil, pure_bind]
    rw [forIn_children n.children w.attrs hc hattrs _ (by
      intro c a hct hok r
      rw [hct, attrText, splitInline_attr a.1 hok.1 a.2 hok.2.1 hok.2.2]
      simp [trim]), bind_pure]
    rfl


theorem head_words (n : Node) (h : String) (ws : List String) (hp : ∀ x ∈ h :: ws, PlainWord x)
    (hn : n.text = joinAt ' ' (h :: ws)) : n.head = h := by
  simp only [Node.head, hn, words_joinAt _ (by simp) hp, List.headD_cons]

theorem rest_words (n : Node) (h : String) (ws : List String) (hp : ∀ x ∈ h :: ws, PlainWord x)
    (hn : n.text = joinAt ' ' (h :: ws)) : n.rest = joinAt ' ' ws := by
  have hs : splitAt ' ' (trim n.text) = h :: ws := by
    rw [hn, trim_joinAt _ (by simp) hp]
    exact splitAt_joinAt ' ' _ (by simp) (fun x hx => plain_noSpace (hp x hx))
  unfold Node.rest
  rw [hs]
  rcases ws with _ | ⟨w, ws'⟩
  · rfl
  · simp only
    rw [intercalate_space, trim_joinAt_plain _ (fun x hx => hp x (List.mem_cons_of_mem _ hx))]

theorem splitAt_one (sep : Char) (w : String) (h : sep ∉ w.toList) : splitAt sep w = [w] := by
  have := splitAt_joinAt sep [w] (by simp) (by simpa using h)
  simpa [joinAt] using this

theorem trim_plain (w : String) (h : PlainWord w) : trim w = w := by
  have := trim_joinAt_plain [w] (by simpa using h)
  simpa [joinAt] using this

/-- A block's or ladder's signature as written: its name, and its parameters
in brackets after it, `raise(H,step)`. -/
structure WSig where
  name : String
  params : List String

/-- A signature's text: the name, then any parameters in brackets, comma-separated. -/
def WSig.text (s : WSig) : String :=
  if s.params = [] then s.name else joinAt '(' [s.name, joinAt ',' s.params ++ ")"]

/-- A signature the reader reads as written: words with no `(`, and no `,`
in a parameter. -/
def WSig.Ok (s : WSig) : Prop :=
  PlainWord s.name ∧ '(' ∉ s.name.toList ∧ ∀ x ∈ s.params, PlainWord x ∧ '(' ∉ x.toList ∧ ',' ∉ x.toList

theorem WSig.text_plain (s : WSig) (h : s.Ok) : PlainWord s.text := by
  obtain ⟨hn, -, hp⟩ := h
  unfold WSig.text
  split
  · exact hn
  · refine ⟨by simp [joinAt], fun c hc => ?_⟩
    rcases mem_joinAt hc with rfl | ⟨w, hw, hc⟩
    · decide
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hn.2 c hc
      · simp only [String.toList_append, List.mem_append] at hc
        rcases hc with hc | hc
        · rcases mem_joinAt hc with rfl | ⟨x, hx, hc⟩
          · decide
          · exact (hp x hx).1.2 c hc
        · simp at hc; subst hc; decide

/-- `parseSignature` reads a written signature as its name and parameters. -/
theorem parseSignature_text (s : WSig) (h : s.Ok) (loc : Loc) :
    parseSignature s.text loc = .ok (s.name, s.params) := by
  have hpl := s.text_plain h
  obtain ⟨hn, hno, hp⟩ := h
  unfold parseSignature
  rw [trim_plain _ hpl]
  unfold WSig.text
  split
  · rename_i he
    simp only [splitAt_one '(' s.name hno, he]
    rfl
  · have hin : '(' ∉ (joinAt ',' s.params ++ ")").toList := by
      intro hc
      simp only [String.toList_append, List.mem_append] at hc
      rcases hc with hc | hc
      · rcases mem_joinAt hc with h | ⟨x, hx, hc⟩
        · exact absurd h (by decide)
        · exact (hp x hx).2.1 hc
      · simp at hc
    simp only [splitAt_joinAt '(' [s.name, joinAt ',' s.params ++ ")"] (by simp) (by
      intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hno
      · exact hin)]
    have hend : ("(".intercalate [joinAt ',' s.params ++ ")"]).endsWith ")" = true := by
      unfold String.endsWith
      rw [String.Slice.endsWith_string_iff]
      simp
    have hdrop : String.ofList ("(".intercalate [joinAt ',' s.params ++ ")"]).toList.dropLast = joinAt ',' s.params := by
      simp
    rename_i hne
    simp only [hend, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdrop, trim_plain _ hn,
      splitAt_joinAt ',' s.params hne (fun x hx => (hp x hx).2.2)]
    have hm : s.params.map trim = s.params := by
      conv => rhs; rw [← List.map_id s.params]
      exact List.map_congr_left (fun x hx => trim_plain x (hp x hx).1)
    have hf : s.params.filter (fun x => decide (x ≠ "")) = s.params := by
      rw [List.filter_eq_self]
      intro x hx
      have := (hp x hx).1.1
      simp only [ne_eq, decide_eq_true_eq]
      intro e; subst e; exact this rfl
    rw [hm, hf]
    rfl

/-- An invocation as written: a block's name, then its positional arguments
and its named ones, `raise(H,step=2)`. -/
structure WInv where
  name : String
  positional : List String
  named : List (String × String)

/-- An invocation's text as a signature: positional arguments, then `key=value` ones. -/
def WInv.sig (i : WInv) : WSig := ⟨i.name, i.positional ++ i.named.map (fun kv => joinAt '=' [kv.1, kv.2])⟩

/-- The invocation a written one reads as. -/
def WInv.inv (i : WInv) : Invocation := { name := i.name, named := i.named, positional := i.positional }

/-- A word an argument can hold: no whitespace, `(`, `,` or `=`. -/
def ArgWord (w : String) : Prop := PlainWord w ∧ '(' ∉ w.toList ∧ ',' ∉ w.toList ∧ '=' ∉ w.toList

/-- An invocation the reader reads as written. -/
def WInv.Ok (i : WInv) : Prop :=
  PlainWord i.name ∧ '(' ∉ i.name.toList ∧ (∀ x ∈ i.positional, ArgWord x) ∧
  ∀ kv ∈ i.named, ArgWord kv.1 ∧ ArgWord kv.2

theorem joinAt_pair_toList (sep : Char) (a b : String) : (joinAt sep [a, b]).toList = a.toList ++ sep :: b.toList := by
  simp [joinAt, List.intercalate]

theorem WInv.sig_ok (i : WInv) (h : i.Ok) : i.sig.Ok := by
  obtain ⟨hn, hno, hp, hk⟩ := h
  refine ⟨hn, hno, fun x hx => ?_⟩
  simp only [WInv.sig, List.mem_append, List.mem_map] at hx
  rcases hx with hx | ⟨kv, hkv, rfl⟩
  · exact ⟨(hp x hx).1, (hp x hx).2.1, (hp x hx).2.2.1⟩
  · obtain ⟨⟨⟨k1, k2⟩, k3, k4, -⟩, ⟨⟨v1, v2⟩, v3, v4, -⟩⟩ := hk kv hkv
    refine ⟨⟨by simp [joinAt_pair_toList], fun c hc => ?_⟩, fun hc => ?_, fun hc => ?_⟩
    all_goals rw [joinAt_pair_toList] at hc; simp only [List.mem_append, List.mem_cons] at hc
    · rcases hc with hc | rfl | hc
      · exact k2 c hc
      · decide
      · exact v2 c hc
    · rcases hc with hc | hc | hc
      · exact k3 hc
      · exact absurd hc (by decide)
      · exact v3 hc
    · rcases hc with hc | hc | hc
      · exact k4 hc
      · exact absurd hc (by decide)
      · exact v4 hc

theorem forIn_args {F : String → (List (String × String)) × List String →
      Parse (ForInStep ((List (String × String)) × List String))}
    (pos : List String) (named : List (String × String))
    (hpos : ∀ g ∈ pos, ∀ acc, F g ([], acc) = .ok (.yield ([], acc ++ [g])))
    (hnam : ∀ kv ∈ named, ∀ s, F (joinAt '=' [kv.1, kv.2]) s = .ok (.yield (s.1 ++ [kv], s.2))) (acc : List String) :
    forIn (pos ++ named.map (fun kv => joinAt '=' [kv.1, kv.2])) ([], acc) F = .ok (named, acc ++ pos) := by
  induction pos generalizing acc with
  | cons g pos ih =>
    rw [List.cons_append, List.forIn_cons, hpos g (by simp) acc]
    simp only [bind, Except.bind]
    rw [ih (fun g hg => hpos g (List.mem_cons_of_mem _ hg))]
    simp
  | nil =>
    simp only [List.nil_append, List.append_nil]
    suffices ∀ (nm : List (String × String)), (∀ kv ∈ nm, ∀ s, F (joinAt '=' [kv.1, kv.2]) s = .ok (.yield (s.1 ++ [kv], s.2))) →
        ∀ s, forIn (nm.map (fun kv => joinAt '=' [kv.1, kv.2])) s F = .ok (s.1 ++ nm, s.2) by
      simpa using this named hnam ([], acc)
    intro nm h
    induction nm with
    | nil => intro s; simp [forIn, ForIn.forIn, pure, Except.pure]
    | cons kv nm ih =>
      intro s
      rw [List.map_cons, List.forIn_cons, h kv (by simp) s]
      simp only [bind, Except.bind]
      rw [ih (fun kv hkv => h kv (List.mem_cons_of_mem _ hkv))]
      simp

/-- `parseInvocation` reads a written invocation as itself. -/
theorem parseInvocation_text (i : WInv) (h : i.Ok) (loc : Loc) :
    parseInvocation i.sig.text loc = .ok i.inv := by
  have hsig := i.sig_ok h
  obtain ⟨-, -, hp, hk⟩ := h
  unfold parseInvocation
  rw [parseSignature_text _ hsig]
  simp only [bind, Except.bind, WInv.sig]
  rw [forIn_args i.positional i.named ?_ ?_ []]
  · rfl
  · intro g hg acc
    obtain ⟨hgp, -, -, hge⟩ := hp g hg
    simp only [splitAt_one '=' g hge, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      trim_plain g hgp]
    rfl
  · intro kv hkv st
    obtain ⟨⟨k1, -, -, k4⟩, ⟨v1, -, -, v4⟩⟩ := hk kv hkv
    rw [splitAt_joinAt '=' [kv.1, kv.2] (by simp) (by
      intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact k4
      · exact v4)]
    simp only [trim_plain _ k1, trim_plain _ v1, String.intercalate_singleton]
    rfl

/-- A line of a rule set as written: a setting, a `use` of a block, or a
call rule. -/
inductive WItem where
  | cover
  | fallback
  | «partial»
  | domain (ws : List String)
  | trump (ws : List String)
  | use (inv : WInv)
  | rule (w : WRule)

/-- A rule-set line's words. -/
def WItem.words : WItem → List String
  | .cover => ["cover"]
  | .fallback => ["fallback"]
  | .partial => ["partial"]
  | .domain ws => "domain" :: ws
  | .trump ws => "trump" :: ws
  | .use inv => ["use", inv.sig.text]
  | .rule w => w.headWords

/-- What a written rule-set line does to the body read so far, at node `n`. -/
def WItem.apply (b : Body) (n : Node) : WItem → Parse Body
  | .cover => pure { b with cover := true }
  | .fallback => pure { b with fallback := true }
  | .partial => pure { b with isPartial := true }
  | .domain ws => pure { b with domain := joinAt ' ' ws }
  | .trump ws => pure { b with trump := joinAt ' ' ws }
  | .use inv => pure { b with items := b.items ++ [.use inv.inv n.loc] }
  | .rule w => do
    let r ← (n.children.zip w.attrs).foldlM
      (fun r ca => applyAttribute r ca.2.1 (joinAt ' ' ca.2.2) ca.1.loc) (w.base n.loc)
    pure { b with items := b.items ++ [.rule r] }

/-- The words that start a rule-set line that is no call rule. -/
def bodyWords : List String := ["cover", "fallback", "partial", "domain", "trump", "use"]

/-- A written rule-set line the reader reads as written: plain words; a `use`
of an invocation read as written; a call rule read as written whose pattern
is none of `bodyWords`. -/
def WItem.Ok : WItem → Prop
  | .domain ws | .trump ws => ∀ x ∈ ws, PlainWord x
  | .use inv => inv.Ok
  | .rule w => w.Ok ∧ w.pattern ∉ bodyWords
  | _ => True

/-- Node `n` holds written line `it`: its text, and the attribute lines
beneath a call rule; nothing beneath a `use`. -/
def WItem.At (n : Node) : WItem → Prop
  | .rule w => n.text = joinAt ' ' w.headWords ∧ n.children.map Node.text = w.attrs.map attrText
  | .use inv => n.text = joinAt ' ' ["use", inv.sig.text] ∧ n.children = []
  | it => n.text = joinAt ' ' it.words

/-- Two lists in step, each pair related by `R`. -/
inductive Both {α γ : Type} (R : α → γ → Prop) : List α → List γ → Prop
  | nil : Both R [] []
  | cons {a : α} {c : γ} {as : List α} {cs : List γ} : R a c → Both R as cs → Both R (a :: as) (c :: cs)

theorem foldlM_zip {α β γ : Type} (F : β → α → Parse β) (G : β → α → γ → Parse β) (R : α → γ → Prop)
    (hF : ∀ a c, R a c → ∀ b, F b a = G b a c) :
    ∀ (as : List α) (cs : List γ), Both R as cs → ∀ b,
      as.foldlM F b = (as.zip cs).foldlM (fun b ac => G b ac.1 ac.2) b := by
  intro as cs h
  induction h with
  | nil => intro b; rfl
  | cons hr _ ih =>
    intro b
    rw [List.foldlM_cons, List.zip_cons_cons, List.foldlM_cons, hF _ _ hr b]
    cases G b _ _ with
    | error e => rfl
    | ok b' => exact ih b'

theorem rule_words_plain (w : WRule) (hw : w.Ok) : ∀ x ∈ w.headWords, PlainWord x := by
  obtain ⟨hp, hneeds, -, -, htag, -⟩ := hw
  intro x hx
  simp only [WRule.headWords, List.mem_cons, List.mem_append, Option.mem_toList, Option.map_eq_some_iff] at hx
  rcases hx with (rfl | hx) | ⟨t, ht, rfl⟩
  · exact hp
  · exact (hneeds x hx).1
  · refine ⟨by simp, fun c hc => ?_⟩
    simp only [String.toList_append, List.mem_append] at hc
    rcases hc with hc | hc
    · simp at hc; subst hc; decide
    · exact htag t ht c hc

/-- `parseBody` reads written rule-set lines as each applied in turn. -/
theorem parseBody_written (nodes : List Node) (items : List WItem)
    (h : Both (fun n it => it.At n ∧ it.Ok) nodes items) :
    parseBody nodes = (nodes.zip items).foldlM (fun b ni => ni.2.apply b ni.1) {} := by
  unfold parseBody
  apply foldlM_zip _ (fun b n it => it.apply b n) _ _ nodes items h
  intro n it ⟨hat, hok⟩ b
  cases it with
  | rule w =>
    have hh := head_words n w.pattern (w.needs ++ (w.tag.map ("@" ++ ·)).toList) (rule_words_plain w hok.1) hat.1
    have hpat := hok.2
    simp only [bodyWords, List.mem_cons, List.not_mem_nil, or_false, not_or] at hpat
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hpat
    rw [hh]
    simp only [WItem.apply]
    rw [parseCallRule_written w hok.1 n hat.1 hat.2]
  | use inv =>
    have hp : ∀ x ∈ ["use", inv.sig.text], PlainWord x := by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨by decide, by decide⟩
      · exact inv.sig.text_plain (inv.sig_ok hok)
    have hr : n.rest = inv.sig.text := by rw [rest_words n "use" _ hp hat.1]; simp [joinAt]
    rw [head_words n "use" _ hp hat.1]
    simp only [hat.2, List.isEmpty_nil, ite_true, hr, parseInvocation_text inv hok n.loc, WItem.apply]
    rfl
  | domain ws =>
    have hp : ∀ x ∈ "domain" :: ws, PlainWord x := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨by decide, by decide⟩
      · exact hok x hx
    rw [head_words n "domain" ws hp hat]
    simp only [rest_words n "domain" ws hp hat, WItem.apply]
  | trump ws =>
    have hp : ∀ x ∈ "trump" :: ws, PlainWord x := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨by decide, by decide⟩
      · exact hok x hx
    rw [head_words n "trump" ws hp hat]
    simp only [rest_words n "trump" ws hp hat, WItem.apply]
  | cover => rw [head_words n "cover" [] (by simp; exact ⟨by decide, by decide⟩) hat]; rfl
  | fallback => rw [head_words n "fallback" [] (by simp; exact ⟨by decide, by decide⟩) hat]; rfl
  | «partial» => rw [head_words n "partial" [] (by simp; exact ⟨by decide, by decide⟩) hat]; rfl

/-- What written rule-set lines beneath `n` read as. -/
def bodyOf (n : Node) (items : List WItem) : Parse Body :=
  (n.children.zip items).foldlM (fun b ni => ni.2.apply b ni.1) {}

/-- The lines beneath `n` are the written rule-set lines `items`. -/
def BodyAt (n : Node) (items : List WItem) : Prop := Both (fun c it => it.At c ∧ it.Ok) n.children items

theorem plain_kw (k : String) (ws : List String) (hk : PlainWord k) (h : ∀ x ∈ ws, PlainWord x) :
    ∀ x ∈ k :: ws, PlainWord x := fun x hx => by
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hk
  · exact h x hx

theorem joinAt_ne_empty (ws : List String) (hw : ws ≠ []) (hp : ∀ x ∈ ws, PlainWord x) :
    (joinAt ' ' ws).isEmpty = false := by
  rcases ws with _ | ⟨x, ws'⟩
  · exact absurd rfl hw
  · rw [Bool.eq_false_iff]; intro h; rw [String.isEmpty_iff] at h
    have := congrArg String.toList h
    rcases ws' with _ | ⟨y, g''⟩
    · simp [joinAt] at this; exact (hp x (by simp)).1 (by simp [this])
    · rw [joinAt_cons_toList _ _ (by simp)] at this; simp at this

/-- An `on` line, its guard's words, and its rule-set lines beneath, read as
the situation. -/
theorem parseDecl_on (p : Program) (n : Node) (g : List String) (items : List WItem)
    (hg : g ≠ []) (hp : ∀ x ∈ g, PlainWord x) (hn : n.text = joinAt ' ' ("on" :: g)) (hb : BodyAt n items)
    (hnew : p.situations.any (guardKey ·.guard == guardKey (joinAt ' ' g)) = false) :
    parseDecl p n = (do
      let b ← bodyOf n items
      pure { p with situations := p.situations ++ [{
        name := s!"on {joinAt ' ' g}", items := b.items, loc := n.loc, kind := .on, cover := b.cover,
        fallback := b.fallback, isPartial := b.isPartial, domain := b.domain, trump := b.trump,
        guard := joinAt ' ' g }] }) := by
  have hpw := plain_kw "on" g ⟨by decide, by decide⟩ hp
  unfold parseDecl
  rw [head_words n "on" g hpw hn]
  simp only [rest_words n "on" g hpw hn, trim_joinAt_plain g hp, joinAt_ne_empty g hg hp, hnew, parseBody_written _ _ hb]
  rfl

/-- A `def` line, its name and its constraint's words, read as the def. -/
theorem parseDecl_def (p : Program) (n : Node) (name : String) (body : List String)
    (hb : body ≠ []) (hp : ∀ x ∈ name :: body, PlainWord x) (hn : n.text = joinAt ' ' ("def" :: name :: body))
    (hnew : p.defs.any (·.1 == name) = false) :
    parseDecl p n = .ok { p with defs := p.defs ++ [(name, joinAt ' ' body, n.loc)] } := by
  have hpw := plain_kw "def" _ ⟨by decide, by decide⟩ hp
  have hbp : ∀ x ∈ body, PlainWord x := fun x hx => hp x (List.mem_cons_of_mem _ hx)
  unfold parseDecl
  rw [head_words n "def" _ hpw hn]
  simp only [rest_words n "def" _ hpw hn]
  rw [splitAt_joinAt ' ' _ (by simp) (fun x hx => plain_noSpace (hp x hx))]
  simp only [intercalate_space, trim_joinAt_plain body hbp, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    joinAt_ne_empty body hb hbp, hnew]
  rfl

/-- A `const` line, a lower-case name and a whole number, read as the const. -/
theorem parseDecl_const (p : Program) (n : Node) (name : String) (v : Nat)
    (hp : PlainWord name) (hl : isLowerName name = true) (hn : n.text = joinAt ' ' ["const", name, String.ofList (natDigits v)])
    (hc : n.children = []) (hnew : p.consts.any (·.1 == name) = false) :
    parseDecl p n = .ok { p with consts := p.consts ++ [(name, v, n.loc)] } := by
  have hd : PlainWord (String.ofList (natDigits v)) := by
    refine ⟨by simpa using natDigits_ne_nil v, fun c hc => ?_⟩
    simp only [String.toList_ofList] at hc
    obtain ⟨k, hk, rfl⟩ := natDigits_mem v c hc
    exact (digit_facts k hk).2.2.1
  have hp3 : ∀ x ∈ ["const", name, String.ofList (natDigits v)], PlainWord x := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide⟩
    · exact hp
    · exact hd
  unfold parseDecl
  rw [head_words n "const" _ hp3 hn]
  simp only [rest_words n "const" _ hp3 hn]
  rw [splitAt_joinAt ' ' _ (by simp) (fun x hx => plain_noSpace (hp3 x (List.mem_cons_of_mem _ hx)))]
  simp only [intercalate_space, trim_joinAt_plain [String.ofList (natDigits v)] (fun x hx => by
      simp only [List.mem_singleton] at hx; exact hx ▸ hd)]
  rw [show joinAt ' ' [String.ofList (natDigits v)] = String.ofList (natDigits v) by simp [joinAt]]
  simp only [natOf_natDigits, hc, List.isEmpty_nil, hl, hnew, Bool.not_true, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte]
  rfl

/-- A `block` or `ladder` line, its signature, and its rule-set lines beneath
read as a body with no `partial`, read as the rule set. -/
theorem parseDecl_block (p : Program) (n : Node) (kw : String) (sig : WSig) (items : List WItem) (b : Body)
    (hk : kw = "block" ∨ kw = "ladder") (hs : sig.Ok) (hn : n.text = joinAt ' ' [kw, sig.text])
    (hb : BodyAt n items) (hbo : bodyOf n items = .ok b) (hpart : b.isPartial = false)
    (hnew : p.blocks.any (·.1 == sig.name) = false) :
    let kind := if kw = "block" then SetKind.block else .ladder
    parseDecl p n = .ok { p with blocks := p.blocks ++ [(sig.name,
      { name := sig.name, params := sig.params, items := b.items, loc := n.loc, kind := kind,
        cover := b.cover || kind == .ladder, domain := b.domain, trump := b.trump })] } := by
  have hpw : ∀ x ∈ [kw, sig.text], PlainWord x := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · rcases hk with rfl | rfl <;> exact ⟨by decide, by decide⟩
    · exact sig.text_plain hs
  have hr : n.rest = sig.text := by
    rw [rest_words n kw [sig.text] hpw hn]; simp [joinAt]
  unfold bodyOf at hbo
  intro kind
  rcases hk with rfl | rfl
  all_goals
    unfold parseDecl
    rw [head_words n _ _ hpw hn]
    simp only [hr, parseSignature_text sig hs, parseBody_written _ _ hb, hbo]
    simp only [bind, Except.bind, hpart, hnew, Bool.false_eq_true, ↓reduceIte]
    rfl

/-- An `open` line and its rule-set lines beneath, read as a body with no
`partial`, read as the root, or added to the root read so far. -/
theorem parseDecl_open (p : Program) (n : Node) (items : List WItem) (b : Body)
    (hn : n.text = "open") (hb : BodyAt n items) (hbo : bodyOf n items = .ok b) (hpart : b.isPartial = false) :
    parseDecl p n = .ok { p with root := some (match p.root with
      | some r => { r with items := r.items ++ b.items, cover := r.cover || b.cover }
      | none => { name := "__root__", items := b.items, loc := n.loc, kind := .root, cover := b.cover,
                  domain := b.domain, trump := b.trump }) } := by
  have hh : n.head = "open" := head_words n "open" [] (by simp; exact ⟨by decide, by decide⟩) (by simp [hn, joinAt])
  unfold bodyOf at hbo
  unfold parseDecl
  rw [hh]
  simp only [parseBody_written _ _ hb, hbo]
  simp only [bind, Except.bind, hpart, Bool.false_eq_true, ↓reduceIte]
  cases p.root <;> rfl


theorem cutOn_cons_step (sep : List Char) (hs : sep ≠ []) (c : Char) (rest p : List Char) (ps : List (List Char))
    (hp : ¬ sep <+: c :: rest) (h : cutOn sep rest = p :: ps) : cutOn sep (c :: rest) = (c :: p) :: ps := by
  rw [cutOn.eq_def]
  simp only [hs, dite_false, hp, ite_false, h]

/-- Two spaces. -/
def gap : List Char := [' ', ' ']

theorem cutOn_word (w T p : List Char) (ps : List (List Char)) (hw : ' ' ∉ w) (hT : cutOn gap T = p :: ps) :
    cutOn gap (w ++ T) = (w ++ p) :: ps := by
  induction w with
  | nil => simpa using hT
  | cons c w ih =>
    have hc : c ≠ ' ' := fun e => hw (e ▸ List.mem_cons_self)
    rw [List.cons_append, cutOn_cons_step gap (by simp [gap]) c _ _ _ (by simp [gap]; exact fun e => absurd e.symm hc)
      (ih (fun h => hw (List.mem_cons_of_mem _ h)))]
    rfl

/-- Plain words joined by single spaces hold no two spaces running: the
text before a gap reads as one piece. -/
theorem cutOn_joinAt (ws : List String) (hne : ws ≠ []) (h : ∀ w ∈ ws, PlainWord w) (T p : List Char)
    (ps : List (List Char)) (hT : cutOn gap T = p :: ps) :
    cutOn gap ((joinAt ' ' ws).toList ++ T) = ((joinAt ' ' ws).toList ++ p) :: ps := by
  induction ws with
  | nil => exact absurd rfl hne
  | cons w ws ih =>
    cases ws with
    | nil =>
      have : (joinAt ' ' [w]).toList = w.toList := by simp [joinAt]
      rw [this]; exact cutOn_word _ _ _ _ (plain_noSpace (h w (by simp))) hT
    | cons w2 ws' =>
      have ih' := ih (by simp) (fun x hx => h x (List.mem_cons_of_mem _ hx))
      rw [joinAt_cons_toList _ _ (by simp)]
      obtain ⟨c, cs, e⟩ : ∃ c cs, (joinAt ' ' (w2 :: ws')).toList = c :: cs := by
        cases hh : (joinAt ' ' (w2 :: ws')).toList with
        | nil =>
          have := joinAt_ne_empty (w2 :: ws') (by simp) (fun x hx => h x (List.mem_cons_of_mem _ hx))
          simp [← String.toList_inj, hh] at this
        | cons c cs => exact ⟨c, cs, rfl⟩
      have hc : c ≠ ' ' := by
        have := (joinAt_ends (w2 :: ws') (by simp) (fun x hx => h x (List.mem_cons_of_mem _ hx))).1 c (by simp [e])
        intro e'; subst e'; exact absurd this (by decide)
      have step : cutOn gap (' ' :: ((joinAt ' ' (w2 :: ws')).toList ++ T)) =
          (' ' :: ((joinAt ' ' (w2 :: ws')).toList ++ p)) :: ps := by
        apply cutOn_cons_step gap (by simp [gap]) ' ' _ _ _ _ ih'
        rw [e]; simp [gap]; exact fun e => hc e.symm
      rw [List.append_assoc, List.cons_append, cutOn_word _ _ _ _ (plain_noSpace (h w (by simp))) step]
      simp

theorem joinAt_toList_ne (ws : List String) (hw : ws ≠ []) (hp : ∀ x ∈ ws, PlainWord x) :
    (joinAt ' ' ws).toList ≠ [] := by
  rcases ws with _ | ⟨x, ws'⟩
  · exact absurd rfl hw
  · rcases ws' with _ | ⟨y, ws''⟩
    · simpa [joinAt] using (hp x (by simp)).1
    · rw [joinAt_cons_toList _ _ (by simp)]; simp

theorem intercalate_head {α : Type} (sep a : List α) (L : List (List α)) (h : L ≠ []) :
    sep.intercalate (a :: L) = a ++ sep ++ sep.intercalate L := by
  rcases L with _ | ⟨b, L⟩
  · exact absurd rfl h
  · rw [List.intercalate_cons_cons]

/-- Joining `cutOn`'s pieces with the separator gives back the text. -/
theorem cutOn_intercalate (sep : List Char) : ∀ cs, sep.intercalate (cutOn sep cs) = cs := by
  intro cs
  induction h : cs.length using Nat.strongRecOn generalizing cs with
  | _ k ih =>
    rw [cutOn.eq_def]
    by_cases hs : sep = []
    · simp [hs]
    · simp only [hs, dite_false]
      by_cases hp : sep <+: cs
      · simp only [hp, ite_true]
        obtain ⟨r, rfl⟩ := hp
        rw [intercalate_head _ _ _ (cutOn_ne_nil _ _), List.drop_left,
          ih r.length (by subst h; simp; exact List.length_pos_iff.mpr hs) r rfl]
        simp
      · simp only [hp, ite_false]
        rcases cs with _ | ⟨c, rest⟩
        · rfl
        · have ihr := ih rest.length (by subst h; simp) rest rfl
          rcases hc : cutOn sep rest with _ | ⟨p, ps⟩
          · exact absurd hc (cutOn_ne_nil _ _)
          · dsimp only
            rw [hc]
            rw [hc] at ihr
            rcases ps with _ | ⟨q, qs⟩
            · simpa using ihr
            · rw [List.intercalate_cons_cons] at ihr ⊢
              simp [← ihr]

theorem joinAt_blanks_toList (m : Nat) (B : List String) (hB : B ≠ []) :
    (joinAt ' ' (List.replicate m "" ++ B)).toList = List.replicate m ' ' ++ (joinAt ' ' B).toList := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, joinAt_cons_toList _ _ (by simp [hB]), ih]
    simp [List.replicate_succ]

theorem joinAt_wide_toList (A B : List String) (m : Nat) (hA : A ≠ []) (hB : B ≠ []) :
    (joinAt ' ' (A ++ List.replicate m "" ++ B)).toList =
      (joinAt ' ' A).toList ++ ' ' :: (List.replicate m ' ' ++ (joinAt ' ' B).toList) := by
  induction A with
  | nil => exact absurd rfl hA
  | cons a A ih =>
    rcases A with _ | ⟨a2, A'⟩
    · rw [List.singleton_append, List.cons_append, joinAt_cons_toList _ _ (by simp [hB]), joinAt_blanks_toList m B hB]
      simp [joinAt]
    · rw [List.cons_append, List.cons_append, joinAt_cons_toList a _ (by simp), ← List.cons_append,
        ih (by simp), joinAt_cons_toList a (a2 :: A') (by simp)]
      simp

theorem trim_wide (A B : List String) (m : Nat) (hA : A ≠ []) (hB : B ≠ []) (pa : ∀ x ∈ A, PlainWord x)
    (pb : ∀ x ∈ B, PlainWord x) :
    trim (joinAt ' ' (A ++ List.replicate m "" ++ B)) = joinAt ' ' (A ++ List.replicate m "" ++ B) := by
  have e := joinAt_wide_toList A B m hA hB
  have h1 := (joinAt_ends A hA pa).1
  have h2 := (joinAt_ends B hB pb).2
  have := trim_of (joinAt ' ' (A ++ List.replicate m "" ++ B)).toList (fun x hx => by
      rw [e] at hx
      rcases hh : (joinAt ' ' A).toList with _ | ⟨c, cs⟩
      · exact absurd hh (joinAt_toList_ne A hA pa)
      · rw [hh] at hx; exact h1 x (by rw [hh]; simpa using hx))
    (fun x hx => by
      rw [e, List.getLast?_append, List.getLast?_cons, List.getLast?_append] at hx
      rcases hh : (joinAt ' ' B).toList.getLast? with _ | c
      · exact absurd (List.getLast?_eq_none_iff.mp hh) (joinAt_toList_ne B hB pb)
      · simp only [hh, Option.some_or, Option.getD_some] at hx
        cases hx; exact h2 _ hh)
  simpa using this

theorem trim_spaces (m : Nat) (cs : List Char) :
    trim (String.ofList (List.replicate m ' ' ++ cs)) = trim (String.ofList cs) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, List.cons_append, trim_space, ih]

theorem intercalate_ofList (sep : String) (L : List (List Char)) :
    sep.intercalate (L.map String.ofList) = String.ofList (sep.toList.intercalate L) := by
  apply String.toList_inj.mp
  rw [String.toList_intercalate]
  simp [List.map_map, Function.comp_def]

/-- A `condition` or `class` line as written: its keyword, its header's
words, two spaces and `wide` more, its body's words. -/
def gapLine (kw : String) (header : List String) (wide : Nat) (body : List String) : String :=
  joinAt ' ' (kw :: (header ++ List.replicate (wide + 1) "" ++ body))

theorem splitHeader_gap (n : Node) (kw : String) (header : List String) (wide : Nat) (body : List String)
    (hk : PlainWord kw) (hh : header ≠ []) (hb : body ≠ []) (ph : ∀ x ∈ header, PlainWord x)
    (pb : ∀ x ∈ body, PlainWord x) (hn : n.text = gapLine kw header wide body) :
    n.head = kw ∧ splitHeader n = (header, joinAt ' ' body) := by
  have pk := plain_kw kw header hk ph
  have nsp : ∀ w ∈ kw :: (header ++ List.replicate (wide + 1) "" ++ body), ' ' ∉ w.toList := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact plain_noSpace hk
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_append.mp hw with hw | hw
      · exact plain_noSpace (ph w hw)
      · rw [List.eq_of_mem_replicate hw]; simp
    · exact plain_noSpace (pb w hw)
  have tg := trim_wide (kw :: header) body (wide + 1) (by simp) hb pk pb
  rw [List.cons_append, List.cons_append] at tg
  have hsp := splitAt_joinAt ' ' _ (by simp) nsp
  refine ⟨?_, ?_⟩
  · have : kw ≠ "" := fun e => hk.1 (by simp [e])
    rw [Node.head, words, hn, gapLine, hsp, List.filter_cons]
    simp [this]
  · have hr : n.rest = joinAt ' ' (header ++ List.replicate (wide + 1) "" ++ body) := by
      unfold Node.rest
      rw [hn, gapLine, tg, hsp]
      rcases hh' : header with _ | ⟨h1, hs⟩
      · exact absurd hh' hh
      · simp only [List.cons_append]
        rw [intercalate_space, ← List.cons_append, ← List.cons_append, ← hh', trim_wide _ _ _ hh hb ph pb]
    have hc : splitOnStr (joinAt ' ' (header ++ List.replicate (wide + 1) "" ++ body)) "  " =
        joinAt ' ' header :: (cutOn gap (List.replicate wide ' ' ++ (joinAt ' ' body).toList)).map String.ofList := by
      unfold splitOnStr
      have hT := cutOn_prefix gap (List.replicate wide ' ' ++ (joinAt ' ' body).toList) (by simp [gap])
      rw [joinAt_wide_toList _ _ _ hh hb, show ("  ".toList) = gap from rfl,
        show ' ' :: (List.replicate (wide + 1) ' ' ++ (joinAt ' ' body).toList) =
          gap ++ (List.replicate wide ' ' ++ (joinAt ' ' body).toList) by simp [gap, List.replicate_succ],
        cutOn_joinAt header hh ph _ _ _ hT]
      simp
    unfold splitHeader
    simp only [hr, hc, words_joinAt _ hh ph]
    rw [intercalate_ofList, show ("  ".toList) = gap from rfl, cutOn_intercalate, trim_spaces,
      String.ofList_toList, trim_joinAt_plain _ pb, joinAt_ne_empty _ hb pb]
    rfl

/-- A `condition` line, its header's words, two or more spaces and its body's
words, read as the condition. -/
theorem parseDecl_condition (p : Program) (n : Node) (header : List String) (wide : Nat) (body : List String)
    (hh : header ≠ []) (hb : body ≠ []) (ph : ∀ x ∈ header, PlainWord x) (pb : ∀ x ∈ body, PlainWord x)
    (hn : n.text = gapLine "condition" header wide body) (hnew : p.conditions.any (·.header == header) = false) :
    parseDecl p n = .ok { p with conditions := p.conditions ++ [⟨header, joinAt ' ' body, n.loc⟩] } := by
  obtain ⟨hk, hs⟩ := splitHeader_gap n "condition" header wide body ⟨by decide, by decide⟩ hh hb ph pb hn
  have hne : header.isEmpty = false := by cases header <;> simp_all
  unfold parseDecl
  rw [hk]
  simp only [hs, hne, hnew, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- A `class` line, its name, two or more spaces and its body's words, read
as the class. -/
theorem parseDecl_class (p : Program) (n : Node) (name : String) (wide : Nat) (body : List String)
    (hb : body ≠ []) (hp : PlainWord name) (pb : ∀ x ∈ body, PlainWord x)
    (hn : n.text = gapLine "class" [name] wide body) (hnew : p.classes.any (·.name == name) = false) :
    parseDecl p n = .ok { p with classes := p.classes ++ [⟨name, joinAt ' ' body, n.loc⟩] } := by
  obtain ⟨hk, hs⟩ := splitHeader_gap n "class" [name] wide body ⟨by decide, by decide⟩ (by simp) hb
    (by simpa using hp) pb hn
  unfold parseDecl
  rw [hk]
  simp only [hs, hnew, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- An `import` line leaves the program as it is (the loader reads imports). -/
theorem parseDecl_import (p : Program) (n : Node) (ws : List String) (hp : ∀ x ∈ ws, PlainWord x)
    (hn : n.text = joinAt ' ' ("import" :: ws)) : parseDecl p n = .ok p := by
  unfold parseDecl
  rw [head_words n "import" ws (plain_kw _ _ ⟨by decide, by decide⟩ hp) hn]
  rfl

/-- A line beneath `system` as written. -/
inductive WField where
  | name (ws : List String)
  | summary (ws : List String)
  | maxDepth (d : Nat)
  | «extends» (ws : List String)

/-- A field line's words. -/
def WField.words : WField → List String
  | .name ws => "name" :: ws
  | .summary ws => "summary" :: ws
  | .maxDepth d => ["max-depth", String.ofList (natDigits d)]
  | .extends ws => "extends" :: ws

/-- What a field line sets in the program. -/
def WField.apply (p : Program) : WField → Program
  | .name ws => { p with name := joinAt ' ' ws }
  | .summary ws => { p with summary := joinAt ' ' ws }
  | .maxDepth d => { p with maxDepth := d }
  | .extends _ => p

/-- A field line the reader reads as written: plain words. -/
def WField.Ok : WField → Prop
  | .name ws | .summary ws | .extends ws => ∀ x ∈ ws, PlainWord x
  | .maxDepth _ => True

theorem digits_plain (v : Nat) : PlainWord (String.ofList (natDigits v)) := by
  refine ⟨by simpa using natDigits_ne_nil v, fun c hc => ?_⟩
  simp only [String.toList_ofList] at hc
  obtain ⟨k, hk, rfl⟩ := natDigits_mem v c hc
  exact (digit_facts k hk).2.2.1

theorem WField.words_plain (f : WField) (h : f.Ok) : ∀ x ∈ f.words, PlainWord x := by
  cases f with
  | maxDepth d =>
    intro x hx; simp only [WField.words, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨by decide, by decide⟩
    · exact digits_plain d
  | _ ws => exact plain_kw _ _ ⟨by decide, by decide⟩ h

/-- A `system` line, its id, and its field lines beneath, read as the
program with each field set. -/
theorem parseDecl_system (p : Program) (n : Node) (id : String) (fs : List WField) (hid : PlainWord id)
    (hn : n.text = joinAt ' ' ["system", id])
    (hc : Both (fun c f => c.text = joinAt ' ' f.words ∧ f.Ok) n.children fs) :
    parseDecl p n = .ok (fs.foldl WField.apply { p with systemId := id }) := by
  have hp2 : ∀ x ∈ ["system", id], PlainWord x := plain_kw _ _ ⟨by decide, by decide⟩ (by simpa using hid)
  have hr : n.rest = id := by rw [rest_words n "system" [id] hp2 hn]; simp [joinAt]
  have hne : id.isEmpty = false := by
    rw [Bool.eq_false_iff]; intro h; rw [String.isEmpty_iff] at h; subst h; exact hid.1 rfl
  unfold parseDecl
  rw [head_words n "system" _ hp2 hn]
  simp only [hr, hne, Bool.false_eq_true, ↓reduceIte]
  generalize ({ p with systemId := id } : Program) = q
  generalize n.children = cs at hc
  induction hc generalizing q with
  | nil => rfl
  | @cons c f cs fs' hcf _ ih =>
    obtain ⟨ht, hok⟩ := hcf
    have hw := f.words_plain hok
    rw [List.forIn_cons]
    cases f with
    | name ws =>
      rw [head_words c "name" ws hw ht]
      simp only [rest_words c "name" ws hw ht]
      exact ih _
    | summary ws =>
      rw [head_words c "summary" ws hw ht]
      simp only [rest_words c "summary" ws hw ht]
      exact ih _
    | «extends» ws =>
      rw [head_words c "extends" ws hw ht]
      exact ih _
    | maxDepth d =>
      rw [head_words c "max-depth" _ hw ht]
      simp only [rest_words c "max-depth" _ hw ht]
      rw [show joinAt ' ' [String.ofList (natDigits d)] = String.ofList (natDigits d) by simp [joinAt],
        natOf_natDigits]
      exact ih _

theorem forIn_fold {α β : Type} (l : List α) (f : β → α → Parse β) (F : α → β → Parse (ForInStep β))
    (hF : ∀ a ∈ l, ∀ b, F a b = (do let b' ← f b a; pure (.yield b'))) (b : β) :
    forIn l b F = l.foldlM f b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, hF a (by simp) b, List.foldlM_cons]
    cases f b a with
    | error e => rfl
    | ok b' => exact ih (fun a ha => hF a (List.mem_cons_of_mem _ ha)) b'

theorem forIn_skip {α β : Type} (l : List α) (F : α → β → Parse (ForInStep β))
    (hF : ∀ a ∈ l, ∀ b, F a b = pure (.yield b)) (b : β) : forIn l b F = pure b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, hF a (by simp) b]
    exact ih (fun a ha => hF a (List.mem_cons_of_mem _ ha)) b

/-- With no `replace`, `remove` or `extend`, `parseProgram` reads each
declaration in turn. -/
theorem parseProgram_plain (forests : List (List Node)) (base : Program)
    (h : ∀ n ∈ forests.flatten, n.head ≠ "replace" ∧ n.head ≠ "remove" ∧ n.head ≠ "extend") :
    parseProgram forests base = forests.flatten.foldlM parseDecl base := by
  unfold parseProgram
  simp only
  rw [forIn_fold _ parseDecl _ (fun n hn b => by
    obtain ⟨h1, h2, h3⟩ := h n hn
    simp [h1, h2, h3])]
  cases forests.flatten.foldlM parseDecl base with
  | error e => rfl
  | ok q =>
    simp only [bind, Except.bind]
    rw [forIn_skip _ _ (fun n hn b => by
      obtain ⟨h1, h2, h3⟩ := h n hn
      simp [h1, h2])]
    simp only [pure, Except.pure]
    rw [forIn_skip _ _ (fun n hn b => by
      obtain ⟨h1, h2, h3⟩ := h n hn
      simp [h3]; rfl)]
    rfl

theorem inner_words (n : Node) (kw : String) (ws : List String) (hk : PlainWord kw) (hp : ∀ x ∈ ws, PlainWord x)
    (hn : n.text = joinAt ' ' (kw :: ws)) :
    n.head = kw ∧ (inner n).text = joinAt ' ' ws ∧ (inner n).children = n.children ∧ (inner n).loc = n.loc := by
  have h1 := head_words n kw ws (plain_kw kw ws hk hp) hn
  have h2 := rest_words n kw ws (plain_kw kw ws hk hp) hn
  rcases n with ⟨t, l, i, cs⟩
  simp only [inner, Node.text, Node.children, Node.loc]
  exact ⟨h1, h2, trivial, trivial⟩

/-- The text a guard is keyed by in `changed`. -/
def onKey (g : List String) : String := s!"on {guardKey (joinAt ' ' g)}"

/-- A `remove on` line and its guard's words, read as the situation removed. -/
theorem parseRemove_written (p : Program) (n : Node) (g : List String) (changed : List String) (idx : Nat)
    (hp : ∀ x ∈ g, PlainWord x) (hn : n.text = joinAt ' ' ("remove" :: "on" :: g)) (hc : n.children = [])
    (hidx : p.situations.findIdx? (guardKey ·.guard == guardKey (joinAt ' ' g)) = some idx)
    (hch : changed.contains (onKey g) = false) :
    parseRemove p n changed = .ok ({ p with situations := p.situations.eraseIdx idx }, changed ++ [onKey g]) := by
  have hon := plain_kw "on" g ⟨by decide, by decide⟩ hp
  obtain ⟨-, hi, -, -⟩ := inner_words n "remove" ("on" :: g) ⟨by decide, by decide⟩ hon hn
  have hih := head_words (inner n) "on" g hon hi
  have hir := rest_words (inner n) "on" g hon hi
  unfold parseRemove
  simp only [hih, hir, hc, List.isEmpty_nil, bne_self_eq_false, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, hidx]
  simp only [onKey] at hch
  simp only [hch, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- A situation with a body's rules and its `cover`, `fallback` and
`partial` added. -/
def RuleSet.extendBy (t : RuleSet) (b : Body) : RuleSet :=
  { t with
    items := t.items ++ b.items
    cover := t.cover || b.cover
    fallback := t.fallback || b.fallback
    isPartial := t.isPartial || b.isPartial }

/-- An `extend on` line, its guard's words, and its rule-set lines beneath
read as a body with no `domain` or `trump`, read as the situation with the
body's rules and settings added. -/
theorem parseExtend_written (p : Program) (n : Node) (g : List String) (idx : Nat) (items : List WItem) (b : Body)
    (hp : ∀ x ∈ g, PlainWord x) (hn : n.text = joinAt ' ' ("extend" :: "on" :: g))
    (hidx : p.situations.findIdx? (guardKey ·.guard == guardKey (joinAt ' ' g)) = some idx)
    (hb : BodyAt n items) (hbo : bodyOf n items = .ok b) (hd : b.domain = "") (ht : b.trump = "") :
    parseExtend p n = .ok { p with situations := p.situations.set idx (p.situations[idx]!.extendBy b) } := by
  have hon := plain_kw "on" g ⟨by decide, by decide⟩ hp
  obtain ⟨-, hi, hic, -⟩ := inner_words n "extend" ("on" :: g) ⟨by decide, by decide⟩ hon hn
  have hih := head_words (inner n) "on" g hon hi
  have hir := rest_words (inner n) "on" g hon hi
  unfold bodyOf at hbo
  unfold parseExtend
  simp only [hih, hir, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hidx, hic,
    parseBody_written _ _ hb, hbo]
  simp only [bind, Except.bind, hd, ht]
  rfl

theorem body_inner (n : Node) (items : List WItem) : BodyAt (inner n) items = BodyAt n items ∧
    bodyOf (inner n) items = bodyOf n items := by
  have : (inner n).children = n.children := by rcases n with ⟨t, l, i, cs⟩; simp only [inner, Node.children]
  simp only [BodyAt, bodyOf, this, and_self]

theorem any_of_findIdx {α : Type} (l : List α) (f : α → Bool) (i : Nat) (h : l.findIdx? f = some i) :
    l.any f = true := by
  rw [← List.findIdx?_isSome, h]; rfl

/-- The text `replace` records a changed declaration by: its kind and name. -/
def replaceKey (kind name : String) : String := trim s!"{kind} {name}"

/-- A `replace on` line, its guard's words, and its rule-set lines beneath,
read as the situation put in the place of the one it replaces. -/
theorem parseReplace_on (p : Program) (n : Node) (g : List String) (changed : List String) (idx : Nat)
    (items : List WItem) (b : Body) (hg : g ≠ []) (hp : ∀ x ∈ g, PlainWord x)
    (hn : n.text = joinAt ' ' ("replace" :: "on" :: g)) (hb : BodyAt n items) (hbo : bodyOf n items = .ok b)
    (hidx : p.situations.findIdx? (guardKey ·.guard == guardKey (joinAt ' ' g)) = some idx)
    (hnew : (p.situations.eraseIdx idx).any (guardKey ·.guard == guardKey (joinAt ' ' g)) = false)
    (hch : changed.contains (replaceKey "on" (guardKey (joinAt ' ' g))) = false) :
    parseReplace p n changed = .ok ({ p with situations := (p.situations.eraseIdx idx).insertIdx idx {
        name := s!"on {joinAt ' ' g}", items := b.items, loc := n.loc, kind := .on, cover := b.cover,
        fallback := b.fallback, isPartial := b.isPartial, domain := b.domain, trump := b.trump,
        guard := joinAt ' ' g } }, changed ++ [replaceKey "on" (guardKey (joinAt ' ' g))]) := by
  have hon := plain_kw "on" g ⟨by decide, by decide⟩ hp
  obtain ⟨-, hi, -, hil⟩ := inner_words n "replace" ("on" :: g) ⟨by decide, by decide⟩ hon hn
  have hih := head_words (inner n) "on" g hon hi
  have hir := rest_words (inner n) "on" g hon hi
  obtain ⟨hb', hbo'⟩ := body_inner n items
  have hdecl := parseDecl_on { p with situations := p.situations.eraseIdx idx } (inner n) g items hg hp hi
    (hb'.symm ▸ hb) hnew
  rw [hbo', hbo, hil] at hdecl
  unfold parseReplace
  dsimp only
  rw [hih, hir]
  simp (config := {decide := true}) only []
  simp only [any_of_findIdx _ _ _ hidx, hidx, pure, Except.pure, bind, Except.bind]
  simp only [replaceKey] at hch ⊢
  simp only [hch, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.getD_some, hdecl]
  simp only [bind, Except.bind, pure, Except.pure, List.dropLast_concat, List.getLast!_eq_getLast?_getD,
    List.getLast?_concat, Option.getD_some]

theorem any_filter_ne {β : Type} (l : List (String × β)) (name : String) :
    (l.filter (·.1 != name)).any (·.1 == name) = false := by
  rw [Bool.eq_false_iff]
  intro h
  simp only [List.any_eq_true, List.mem_filter, bne_iff_ne, ne_eq, beq_iff_eq] at h
  obtain ⟨x, ⟨-, h1⟩, h2⟩ := h
  exact h1 h2

/-- A `replace block` or `replace ladder` line, its signature, and its
rule-set lines beneath, read as the rule set in place of the one it replaces. -/
theorem parseReplace_block (p : Program) (n : Node) (kw : String) (sig : WSig) (changed : List String)
    (items : List WItem) (b : Body) (hk : kw = "block" ∨ kw = "ladder") (hs : sig.Ok)
    (hn : n.text = joinAt ' ' ["replace", kw, sig.text]) (hb : BodyAt n items) (hbo : bodyOf n items = .ok b)
    (hpart : b.isPartial = false)
    (hex : p.blocks.any (fun x => x.1 == sig.name && x.2.kind == (if kw = "block" then .block else .ladder)) = true)
    (hch : changed.contains (replaceKey kw sig.name) = false) :
    let kind := if kw = "block" then SetKind.block else .ladder
    let q := { p with blocks := p.blocks.filter (·.1 != sig.name) }
    parseReplace p n changed = .ok ({ q with blocks := q.blocks ++ [(sig.name,
      { name := sig.name, params := sig.params, items := b.items, loc := n.loc, kind := kind,
        cover := b.cover || kind == .ladder, domain := b.domain, trump := b.trump })] },
      changed ++ [replaceKey kw sig.name]) := by
  intro kind q
  have hkw : PlainWord kw := by rcases hk with rfl | rfl <;> exact ⟨by decide, by decide⟩
  have hsp := sig.text_plain hs
  obtain ⟨-, hi, -, hil⟩ := inner_words n "replace" [kw, sig.text] ⟨by decide, by decide⟩
    (plain_kw _ _ hkw (by simpa using hsp)) hn
  have hih := head_words (inner n) kw [sig.text] (plain_kw _ _ hkw (by simpa using hsp)) hi
  have hir : (inner n).rest = sig.text := by
    rw [rest_words (inner n) kw [sig.text] (plain_kw _ _ hkw (by simpa using hsp)) hi]; simp [joinAt]
  obtain ⟨hb', hbo'⟩ := body_inner n items
  have hdecl := parseDecl_block q (inner n) kw sig items b hk hs hi (hb'.symm ▸ hb) (hbo' ▸ hbo) hpart
    (any_filter_ne _ _)
  rw [hil] at hdecl
  unfold parseReplace
  dsimp only
  rw [hih, hir]
  rcases hk with rfl | rfl
  all_goals
    simp (config := {decide := true}) only []
    simp only [parseSignature_text sig hs, bind, Except.bind, pure, Except.pure]
    simp only [replaceKey] at hch ⊢
    rw [hdecl]
    simp (config := {decide := true}) only [↓reduceIte] at hex ⊢
    simp only [hex, hch, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl

/-- A `replace def` line, its name and its constraint's words, read as the def
in place of the one it replaces. -/
theorem parseReplace_def (p : Program) (n : Node) (name : String) (body : List String) (changed : List String)
    (hb : body ≠ []) (hp : ∀ x ∈ name :: body, PlainWord x)
    (hn : n.text = joinAt ' ' ("replace" :: "def" :: name :: body))
    (hex : p.defs.any (·.1 == name) = true) (hch : changed.contains (replaceKey "def" name) = false) :
    let q := { p with defs := p.defs.filter (·.1 != name) }
    parseReplace p n changed = .ok ({ q with defs := q.defs ++ [(name, joinAt ' ' body, n.loc)] },
      changed ++ [replaceKey "def" name]) := by
  intro q
  have hd := plain_kw "def" _ ⟨by decide, by decide⟩ hp
  obtain ⟨-, hi, -, hil⟩ := inner_words n "replace" ("def" :: name :: body) ⟨by decide, by decide⟩ hd hn
  have hih := head_words (inner n) "def" _ hd hi
  have hir := rest_words (inner n) "def" _ hd hi
  have hdecl := parseDecl_def q (inner n) name body hb hp hi (any_filter_ne _ _)
  rw [hil] at hdecl
  unfold parseReplace
  dsimp only
  rw [hih, hir, words_joinAt_plain _ hp]
  simp (config := {decide := true}) only [List.headD_cons]
  simp only [replaceKey] at hch ⊢
  simp only [bind, Except.bind, pure, Except.pure, hex, hch, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hdecl]

/-- A `replace const` line, its name and a whole number, read as the const
in place of the one it replaces. -/
theorem parseReplace_const (p : Program) (n : Node) (name : String) (v : Nat) (changed : List String)
    (hp : PlainWord name) (hl : isLowerName name = true)
    (hn : n.text = joinAt ' ' ["replace", "const", name, String.ofList (natDigits v)]) (hc : n.children = [])
    (hex : p.consts.any (·.1 == name) = true) (hch : changed.contains (replaceKey "const" name) = false) :
    let q := { p with consts := p.consts.filter (·.1 != name) }
    parseReplace p n changed = .ok ({ q with consts := q.consts ++ [(name, v, n.loc)] },
      changed ++ [replaceKey "const" name]) := by
  intro q
  have hw : ∀ x ∈ [name, String.ofList (natDigits v)], PlainWord x := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hp
    · exact digits_plain v
  have hd := plain_kw "const" _ ⟨by decide, by decide⟩ hw
  obtain ⟨-, hi, hic, hil⟩ := inner_words n "replace" ["const", name, String.ofList (natDigits v)]
    ⟨by decide, by decide⟩ hd hn
  have hih := head_words (inner n) "const" _ hd hi
  have hir := rest_words (inner n) "const" _ hd hi
  have hdecl := parseDecl_const q (inner n) name v hp hl hi (hic.trans hc) (any_filter_ne _ _)
  rw [hil] at hdecl
  unfold parseReplace
  dsimp only
  rw [hih, hir, words_joinAt_plain _ hw]
  simp (config := {decide := true}) only [List.headD_cons]
  simp only [replaceKey] at hch ⊢
  simp only [bind, Except.bind, pure, Except.pure, hex, hch, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hdecl]

theorem forIn_filter {α β : Type} (l : List α) (c : α → Bool) (f : β → α → Parse β)
    (F : α → β → Parse (ForInStep β))
    (hF : ∀ a ∈ l, ∀ b, F a b = if c a then (do let b' ← f b a; pure (.yield b')) else pure (.yield b)) (b : β) :
    forIn l b F = (l.filter c).foldlM f b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, hF a (by simp) b, List.filter_cons]
    have ih' := ih (fun a ha => hF a (List.mem_cons_of_mem _ ha))
    cases hc : c a with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih' b
    | true =>
      simp only [↓reduceIte, List.foldlM_cons]
      cases f b a with
      | error e => rfl
      | ok b' => exact ih' b'

/-- Whether a line is a declaration, read in the first pass. -/
def isDeclLine (n : Node) : Bool := n.head != "replace" && n.head != "remove" && n.head != "extend"

/-- Whether a line removes or replaces, read in the second pass. -/
def isChangeLine (n : Node) : Bool := n.head == "remove" || n.head == "replace"

/-- A remove or replace line applied to the program and the changes so far. -/
def changeStep (pc : Program × List String) (n : Node) : Parse (Program × List String) :=
  if n.head == "remove" then parseRemove pc.1 n pc.2 else parseReplace pc.1 n pc.2

/-- `parseProgram` reads in three passes: each declaration in turn, then each
`remove` and `replace`, then each `extend`. -/
theorem parseProgram_passes (forests : List (List Node)) (base : Program) :
    parseProgram forests base = (do
      let p ← (forests.flatten.filter isDeclLine).foldlM parseDecl base
      let pc ← (forests.flatten.filter isChangeLine).foldlM changeStep (p, [])
      (forests.flatten.filter (·.head == "extend")).foldlM parseExtend pc.1) := by
  unfold parseProgram
  simp only
  rw [forIn_filter _ isDeclLine parseDecl _ (fun n _ b => by simp only [isDeclLine]; rfl)]
  cases (forests.flatten.filter isDeclLine).foldlM parseDecl base with
  | error e => rfl
  | ok q =>
    simp only [bind, Except.bind]
    rw [forIn_filter _ isChangeLine changeStep _ (fun n _ pc => by
      simp only [isChangeLine, changeStep]
      by_cases h1 : (n.head == "remove") = true
      · simp only [h1, Bool.true_or, ↓reduceIte]
        rcases parseRemove pc.1 n pc.2 with e | ⟨a, c⟩ <;> rfl
      · by_cases h2 : (n.head == "replace") = true
        · simp only [h1, h2, Bool.false_or, ↓reduceIte, Bool.false_eq_true]
          rcases parseReplace pc.1 n pc.2 with e | ⟨a, c⟩ <;> rfl
        · simp only [h1, h2, Bool.false_or, ↓reduceIte, Bool.false_eq_true])]
    cases (forests.flatten.filter isChangeLine).foldlM changeStep (q, []) with
    | error e => rfl
    | ok pc =>
      simp only
      rw [forIn_filter _ (·.head == "extend") parseExtend _ (fun n _ b => by
        by_cases h : (n.head == "extend") = true
        · simp only [h, ↓reduceIte]; rcases parseExtend b n with e | a <;> rfl
        · simp only [h, Bool.false_eq_true, ↓reduceIte])]
      cases (forests.flatten.filter (·.head == "extend")).foldlM parseExtend pc.1 <;> rfl

end Bid.Surface
