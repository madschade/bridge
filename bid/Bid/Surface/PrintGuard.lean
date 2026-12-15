import Bid.Surface.Print
import Bid.Surface.Guard

/-!
Guards as written, printed as tokens, and read back. `WVal`, `WAtom` and
`WGuard` are a value, a clause and a guard as their text says them;
`WGuard.sguard` is what a guard means. `WGuard.toks` prints a guard as tokens,
`,` and `|` chained to the left, `not` before what it negates, and parentheses
where an `and` or `or` stands inside another. A clause naming a condition is
written as its words, with the guard the condition's body reads as. Proved:
the parser reads a printed guard's tokens, followed by nothing or `)` and
more, as its meaning (`gDisj_toks`); `guardTokens` reads tokens printed as
text back (`guardTokens_render`); `expandCondition` reads a condition whose
body is printed tokens, slots filled, as the guard they print
(`expandCondition_text`).

`WClause` is a clause of an `on` or `if` as written, and `clausesText` joins
clauses by `, `. Proved: `parseClauses` reads joined clauses as their meanings
joined by `and` (`parseClauses_text`).
-/

open Bid
namespace Bid.Surface

/-- A seat's word. -/
def whoName : Who → String
  | .me => "me" | .partner => "partner" | .lho => "lho" | .rho => "rho"

/-- A side's word. -/
def teamName : Team → String
  | .us => "us" | .them => "them"

/-- A seat field's word, after its seat. -/
def seatFieldName : SeatField → String
  | .calls => "calls" | .acted => "acted" | .lastCall => "last-call" | .lastBid => "last-bid"
  | .sinceOpening => "since-opening" | .sincePartnerEntered => "since-partner-entered"
  | .competed => "competed" | .partnerActedSince => "partner-acted-since"
  | .partnerBidSince => "partner-bid-since" | .partnerBidSinceCall => "partner-bid-since-call"
  | .ranFromDouble => "ran-from-double" | .range => "range"

/-- A side field's word, after its side. -/
def sideFieldName : SideField → String
  | .fit => "fit" | .suits => "suits" | .force => "force" | .asking => "asking"
  | .lastBid => "last-bid" | .firstActor => "first-actor" | .acted => "acted"

/-- A part's word, after a field. -/
def partName : Part → String
  | .strain => "strain" | .level => "level" | .gameLevel => "game-level" | .tag => "tag"
  | .count => "count" | .last => "last"

/-- What a written field starts from: a state field, or a seat alone (`me`). -/
inductive FieldBase where
  | field (f : Field)
  | who (w : Who)

/-- A field base's words, before its parts. -/
def FieldBase.words : FieldBase → List String
  | .field (.seat w f) => [whoName w, seatFieldName f]
  | .field (.side t f) => [teamName t, sideFieldName f]
  | .field .openingSeat => ["opening", "seat"]
  | .field .openingBid => ["opening", "bid"]
  | .field .standingSeat => ["standing", "seat"]
  | .field .standingBid => ["standing", "bid"]
  | .field .standingLevel => ["standing", "level"]
  | .field .doubled => ["standing", "doubled"]
  | .field .trailingPasses => ["trailing-passes"]
  | .field .depth => ["depth"]
  | .field .flags => ["flags"]
  | .who w => [whoName w]

/-- What a field's base reads as. -/
def FieldBase.expr : FieldBase → Expr
  | .field f => .field f
  | .who w => .who w

/-- A base that takes parts: one of two words. -/
def FieldBase.takesParts (b : FieldBase) : Bool := b.words.length == 2

theorem whoOf_name (w : Who) : whoOf (whoName w) = some w := by cases w <;> rfl
theorem teamOf_name (t : Team) : teamOf (teamName t) = some t := by cases t <;> rfl
theorem seatField_name (f : SeatField) : seatField (seatFieldName f) = some f := by cases f <;> rfl
theorem sideField_name (f : SideField) : sideField (sideFieldName f) = some f := by cases f <;> rfl
theorem partOf_name (p : Part) : partOf (partName p) = some p := by cases p <;> rfl
theorem teamOf_who (w : Who) : teamOf (whoName w) = none := by cases w <;> rfl
theorem whoOf_team (t : Team) : whoOf (teamName t) = none := by cases t <;> rfl

theorem foldlM_parts (loc : Loc) (e : Expr) (ps : List Part) :
    (ps.map partName).foldlM (init := e) (fun e p => match partOf p with
      | some part => pure (Expr.part e part)
      | none => fail loc s!"no part '{p}'" "parts: strain level game-level tag count last") =
      (.ok (ps.foldl .part e) : Parse Expr) := by
  induction ps generalizing e with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons, List.foldlM_cons, partOf_name, List.foldl_cons]; exact ih _

/-- `fieldOf` reads a field's words, then its parts' words, as the field
with its parts. -/
theorem fieldOf_words (loc : Loc) (b : FieldBase) (ps : List Part) (h : ps = [] ∨ b.takesParts = true) :
    fieldOf (b.words ++ ps.map partName) loc = .ok (ps.foldl .part b.expr) := by
  rcases b with f | w
  · cases f with
    | seat w f => simp [fieldOf, FieldBase.words, whoOf_name, seatField_name, FieldBase.expr]; exact foldlM_parts loc _ ps
    | side t f => simp [fieldOf, FieldBase.words, whoOf_team, teamOf_name, sideField_name, FieldBase.expr]; exact foldlM_parts loc _ ps
    | trailingPasses | depth | flags =>
      rcases h with rfl | h
      · rfl
      · simp [FieldBase.takesParts, FieldBase.words] at h
    | _ => simp [fieldOf, FieldBase.words, whoOf, teamOf, FieldBase.expr] <;> exact foldlM_parts loc _ ps
  · rcases h with rfl | h
    · cases w <;> rfl
    · simp [FieldBase.takesParts, FieldBase.words] at h

/-- Words joined by `sep`. -/
def joinAt (sep : Char) (ws : List String) : String := String.ofList ([sep].intercalate (ws.map String.toList))

/-- Words joined by dots. -/
def dotted (ws : List String) : String := joinAt '.' ws

theorem cutAt_noSep (sep : Char) (w : List Char) (h : sep ∉ w) : cutAt sep w = [w] := by
  induction w with
  | nil => rfl
  | cons c cs ih =>
    have hc : c ≠ sep := fun e => h (e ▸ List.mem_cons_self)
    have := ih (fun m => h (List.mem_cons_of_mem _ m))
    simp [cutAt, hc, this]

theorem cutAt_append (sep : Char) (w rest : List Char) (h : sep ∉ w) :
    cutAt sep (w ++ sep :: rest) = w :: cutAt sep rest := by
  induction w with
  | nil => simp [cutAt]
  | cons c cs ih =>
    have hc : c ≠ sep := fun e => h (e ▸ List.mem_cons_self)
    have := ih (fun m => h (List.mem_cons_of_mem _ m))
    simp [cutAt, hc, this]

/-- Words without `sep`, joined by `sep`, split at `sep`, are the words. -/
theorem splitAt_joinAt (sep : Char) (ws : List String) (hne : ws ≠ []) (h : ∀ w ∈ ws, sep ∉ w.toList) :
    splitAt sep (joinAt sep ws) = ws := by
  induction ws with
  | nil => exact absurd rfl hne
  | cons w ws ih =>
    cases ws with
    | nil => simp [splitAt, joinAt, cutAt_noSep _ _ (h w (by simp))]
    | cons w2 ws =>
      have ih' := ih (by simp) (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [splitAt, joinAt, String.toList_ofList] at ih' ⊢
      simp only [List.map_cons] at ih' ⊢
      rw [List.intercalate_cons_cons, List.append_assoc, List.singleton_append, cutAt_append _ _ _ (h w (by simp)), List.map_cons, ih']
      simp

private theorem no_dots : (∀ w : Who, '.' ∉ (whoName w).toList) ∧ (∀ t : Team, '.' ∉ (teamName t).toList) ∧
    (∀ f : SeatField, '.' ∉ (seatFieldName f).toList) ∧ (∀ f : SideField, '.' ∉ (sideFieldName f).toList) ∧
    (∀ p : Part, '.' ∉ (partName p).toList) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro x <;> cases x <;> decide +kernel

theorem field_words_noDots (b : FieldBase) (ps : List Part) : ∀ w ∈ b.words ++ ps.map partName, '.' ∉ w.toList := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := no_dots
  intro w hw
  simp only [List.mem_append, List.mem_map] at hw
  rcases hw with hw | ⟨p, -, rfl⟩
  · revert w
    rcases b with f | v
    · cases f with
      | seat v f =>
        simp only [FieldBase.words, List.mem_cons, List.not_mem_nil, or_false]
        rintro w (rfl | rfl)
        · exact h1 v
        · exact h3 f
      | side t f =>
        simp only [FieldBase.words, List.mem_cons, List.not_mem_nil, or_false]
        rintro w (rfl | rfl)
        · exact h2 t
        · exact h4 f
      | _ => simp only [FieldBase.words]; decide +kernel
    · simp only [FieldBase.words, List.mem_cons, List.not_mem_nil, or_false]
      rintro w rfl; exact h1 v
  · exact h5 p

/-- A field's text: its base's words and its parts', joined by dots. -/
def fieldText (b : FieldBase) (ps : List Part) : String := dotted (b.words ++ ps.map partName)

theorem splitAt_fieldText (b : FieldBase) (ps : List Part) :
    splitAt '.' (fieldText b ps) = b.words ++ ps.map partName :=
  splitAt_joinAt '.' _ (by rcases b with f | v <;> (try cases f) <;> simp [FieldBase.words])
    (field_words_noDots b ps)

theorem root_words (b : FieldBase) (ps : List Part) : (b.words ++ ps.map partName).head! ∈ fieldRoots := by
  rcases b with f | v
  · cases f with
    | seat w f => cases w <;> simp [FieldBase.words, whoName, fieldRoots, List.head!]
    | side t f => cases t <;> simp [FieldBase.words, teamName, fieldRoots, List.head!]
    | _ => simp [FieldBase.words, fieldRoots, List.head!]
  · cases v <;> simp [FieldBase.words, whoName, fieldRoots, List.head!]

theorem root_fieldText (b : FieldBase) (ps : List Part) :
    fieldRoots.contains (splitAt '.' (fieldText b ps)).head! = true := by
  rw [splitAt_fieldText]; simpa using root_words b ps

theorem fieldText_ne_other (b : FieldBase) (ps : List Part) : fieldText b ps ≠ "other" := by
  intro h
  have := root_fieldText b ps
  rw [h] at this
  revert this; decide +kernel

/-- A word a guard writes for a value: a strain's letter, `X`, `XX`, `pass`,
a force, a doubling, or a name. -/
def litWord : Value → String
  | .strain (.suit .clubs) => "C" | .strain (.suit .diamonds) => "D"
  | .strain (.suit .hearts) => "H" | .strain (.suit .spades) => "S" | .strain .notrump => "N"
  | .call .double => "X" | .call .redouble => "XX" | .call .pass => "pass"
  | .force .none => "none" | .force .invitational => "invitational" | .force .forcing => "forcing"
  | .force .gameForcing => "game-forcing" | .force .signoff => "signoff"
  | .doubled .undoubled => "undoubled" | .doubled .doubled => "doubled" | .doubled .redoubled => "redoubled"
  | .name w => w
  | _ => ""

/-- Whether `w` reads as a variable in a guard: a slot letter other than a
strain's or `X`. -/
def isVar (w : String) : Bool :=
  isSlot w && w != "C" && w != "D" && w != "H" && w != "S" && w != "N" && w != "X"

/-- A value as a guard writes it: a number, a field with its parts, a
literal word, a variable, or `other` and a class of strains. -/
inductive WVal where
  | num (n : Nat)
  | field (b : FieldBase) (ps : List Part)
  | lit (v : Value)
  | var (x : String)
  | other (cls : String) (strains : List Strain)

/-- A written value's tokens. -/
def WVal.toks : WVal → List GTok
  | .num n => [.num n]
  | .field b ps => [.word (fieldText b ps)]
  | .lit v => [.word (litWord v)]
  | .var x => [.word x]
  | .other c _ => [.word "other", .word c]

/-- What a written value means. -/
def WVal.sexpr : WVal → SExpr
  | .num n => .core (.lit (.nat n))
  | .field b ps => .core (ps.foldl .part b.expr)
  | .lit v => .core (.lit v)
  | .var x => .var x
  | .other _ ss => .other ss

/-- A written value the parser reads in `env`: a seat alone or a one-word
field without parts; a literal word that reads as its value and as no field
or variable; a variable that is one; a class of strains `env` has. -/
def WVal.Ok (env : GEnv) : WVal → Prop
  | .num _ => True
  | .field b ps => ps = [] ∨ b.takesParts = true
  | .lit v => literalOf (litWord v) = v ∧ litWord v ≠ "other" ∧
      fieldRoots.contains (splitAt '.' (litWord v)).head! = false ∧ isVar (litWord v) = false
  | .var x => x ≠ "other" ∧ fieldRoots.contains (splitAt '.' x).head! = false ∧ isVar x = true
  | .other c ss => ∃ lv, classOf env.classes c = some (.bids lv ss)

attribute [local simp] Eat.strip gtake gpeek geat Eat.eat_cons Eat.take

theorem gExpr_val (env : GEnv) (loc : Loc) (v : WVal) (hv : v.Ok env) (rest : List GTok) :
    Eat.strip (gExpr env loc (v.toks ++ rest)) = .ok (v.sexpr, rest) := by
  cases v with
  | num n => simp [gExpr, WVal.toks, WVal.sexpr]
  | field b ps =>
    simp [gExpr, WVal.toks, WVal.sexpr, fieldText_ne_other, root_words, splitAt_fieldText,
      fieldOf_words loc b ps hv, Except.map]
  | lit v =>
    obtain ⟨h1, h2, h3, h4⟩ := hv
    have h3' : ¬ (splitAt '.' (litWord v)).head! ∈ fieldRoots := by simpa using h3
    simp only [isVar, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at h4
    simp [gExpr, WVal.toks, WVal.sexpr, h3']
    rw [ite_eq_right (by rcases h4 with ((((((h | h) | h) | h) | h) | h) | h) <;> simp_all)]
    simp [h1]
  | var x =>
    obtain ⟨h1, h2, h3⟩ := hv
    have h2' : ¬ (splitAt '.' x).head! ∈ fieldRoots := by simpa using h2
    simp only [isVar, Bool.and_eq_true, bne_iff_ne, ne_eq] at h3
    simp [gExpr, WVal.toks, WVal.sexpr, h2', h3]
  | other c ss =>
    obtain ⟨lv, h⟩ := hv
    simp [gExpr, WVal.toks, WVal.sexpr, h]

/-- What a value is tested `in`: a tag (`@weak-two`), a side, a class of the
program, or a field. -/
inductive WAmong where
  | tag (t : String)
  | team (t : Team)
  | cls (name : String) (c : CallClass)
  | field (b : FieldBase) (ps : List Part)

/-- What a value is tested `in`, as its word. -/
def WAmong.word : WAmong → String
  | .tag t => "@" ++ t
  | .team t => teamName t
  | .cls name _ => name
  | .field b ps => fieldText b ps

/-- What a value is tested `in`, as the parser reads it. -/
def WAmong.among : WAmong → Among
  | .tag t => .tag t
  | .team t => .team t
  | .cls _ c => .cls c
  | .field b ps => .expr (ps.foldl .part b.expr)

/-- A class named by what no tag, side or field is, and that `env` has; a
field that is no side or class. -/
def WAmong.Ok (env : GEnv) : WAmong → Prop
  | .tag _ | .team _ => True
  | .cls name c => name.startsWith "@" = false ∧ teamOf name = none ∧ classOf env.classes name = some c
  | .field b ps => (ps = [] ∨ b.takesParts = true) ∧ (fieldText b ps).startsWith "@" = false ∧
      teamOf (fieldText b ps) = none ∧ classOf env.classes (fieldText b ps) = none

/-- A comparison's operator. -/
def cmpText : Cmp → String
  | .eq => "=" | .ne => "!=" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="

theorem cmpOf_text (op : Cmp) : cmpOf (cmpText op) = some op := by cases op <;> rfl

/-- A clause that names no condition: a value alone, compared with another,
tested `in` something, or bound `as` a name. -/
inductive WAtom where
  | holds (a : WVal)
  | cmp (op : Cmp) (a b : WVal)
  | mem (a : WVal) (m : WAmong)
  | bind (a : WVal) (x : String)

/-- An atom's first value. -/
def WAtom.left : WAtom → WVal
  | .holds a | .cmp _ a _ | .mem a _ | .bind a _ => a

/-- A written atom's tokens. -/
def WAtom.toks : WAtom → List GTok
  | .holds a => a.toks
  | .cmp op a b => a.toks ++ .op (cmpText op) :: b.toks
  | .mem a m => a.toks ++ [.word "in", .word m.word]
  | .bind a x => a.toks ++ [.word "as", .word x]

/-- What a written atom means. -/
def WAtom.sguard : WAtom → SGuard
  | .holds a => .holds a.sexpr
  | .cmp op a b => .cmp op a.sexpr b.sexpr
  | .mem a m => .mem a.sexpr m.among
  | .bind a x => .bind a.sexpr x

/-- An atom the parser reads in `env`: its values and what it tests `in`
read, and a literal word first neither `not` nor naming a condition. -/
def WAtom.Ok (env : GEnv) (x : WAtom) : Prop :=
  (match x with
    | .holds a => a.Ok env
    | .cmp _ a b => a.Ok env ∧ b.Ok env
    | .mem a m => a.Ok env ∧ m.Ok env
    | .bind a _ => a.Ok env) ∧
  ∀ v, x.left = .lit v → litWord v ≠ "not" ∧ matchCondition env.conditions (clauseWords x.toks).1 = none

/-- What follows a clause: nothing, or `,`, `|` or `)`. -/
def Stops (rest : List GTok) : Prop :=
  rest = [] ∨ ∃ o more, rest = .op o :: more ∧ (o = "," ∨ o = "|" ∨ o = ")")

theorem gValue_atom (env : GEnv) (loc : Loc) (x : WAtom) (hx : x.Ok env) (rest : List GTok) (hr : Stops rest) :
    Eat.strip (gValue env loc (x.toks ++ rest)) = .ok (x.sguard, rest) := by
  obtain ⟨hv, -⟩ := hx
  cases x with
  | holds a =>
    obtain ⟨h, e⟩ := Eat.of_strip (gExpr_val env loc a hv rest)
    rcases hr with rfl | ⟨o, more, rfl, ho⟩
    · simp [gValue, WAtom.toks, WAtom.sguard, e]
    · rcases ho with rfl | rfl | rfl <;> simp [gValue, WAtom.toks, WAtom.sguard, e, cmpOf]
  | cmp op a b =>
    obtain ⟨h1, e1⟩ := Eat.of_strip (gExpr_val env loc a hv.1 (.op (cmpText op) :: (b.toks ++ rest)))
    obtain ⟨h2, e2⟩ := Eat.of_strip (gExpr_val env loc b hv.2 rest)
    rw [WAtom.toks, List.append_assoc, List.cons_append]
    simp only [gValue, Eat.bind_apply, e1]
    simp [WAtom.sguard, e2, cmpOf_text]
  | mem a m =>
    obtain ⟨h1, e1⟩ := Eat.of_strip (gExpr_val env loc a hv.1 (.word "in" :: .word m.word :: rest))
    rw [WAtom.toks, List.append_assoc, List.cons_append, List.cons_append, List.nil_append]
    simp only [gValue, Eat.bind_apply, e1]
    rcases m with t | t | ⟨name, c⟩ | ⟨b, ps⟩
    · simp [WAtom.sguard, WAmong.word, WAmong.among]
    · cases t <;> simp [WAtom.sguard, WAmong.word, WAmong.among, teamName, teamOf]
    · obtain ⟨h2, h3, h4⟩ := hv.2
      simp at h2
      simp [WAtom.sguard, WAmong.word, WAmong.among, h2, h3, h4]
    · obtain ⟨h0, h2, h3, h4⟩ := hv.2
      simp at h2
      simp [WAtom.sguard, WAmong.word, WAmong.among, h2, h3, h4, root_words, splitAt_fieldText,
        fieldOf_words loc b ps h0, Except.map]
  | bind a x =>
    obtain ⟨h1, e1⟩ := Eat.of_strip (gExpr_val env loc a hv (.word "as" :: .word x :: rest))
    rw [WAtom.toks, List.append_assoc, List.cons_append, List.cons_append, List.nil_append]
    simp only [gValue, Eat.bind_apply, e1]
    simp [WAtom.sguard]

/-- Tokens with no `,`, `|` or `)` among them. -/
def NoStop (ts : List GTok) : Prop := ∀ o, GTok.op o ∈ ts → o ≠ "," ∧ o ≠ "|" ∧ o ≠ ")"

theorem clauseWords_nil : clauseWords [] = ([], ⟨[], Nat.le_refl _⟩) := by rw [clauseWords]

theorem clauseWords_stops (rest : List GTok) (hr : Stops rest) : (clauseWords rest).1 = [] ∧ (clauseWords rest).2.1 = rest := by
  rcases hr with rfl | ⟨o, more, rfl, ho⟩
  · simp [clauseWords_nil]
  · rcases ho with rfl | rfl | rfl <;> simp [clauseWords]

/-- A clause's words read on to the first `,`, `|` or `)`. -/
theorem clauseWords_append (ts rest : List GTok) (h : NoStop ts) (hr : Stops rest) :
    (clauseWords (ts ++ rest)).1 = (clauseWords ts).1 ∧ (clauseWords (ts ++ rest)).2.1 = rest := by
  induction ts with
  | nil => simpa [clauseWords_nil] using clauseWords_stops rest hr
  | cons t ts ih =>
    have ih' := ih (fun o ho => h o (List.mem_cons_of_mem _ ho))
    rcases t with w | o | n
    · simp [clauseWords, ih'.1, ih'.2]
    · obtain ⟨h1, h2, h3⟩ := h o List.mem_cons_self
      simp [clauseWords, h1, h2, h3, ih'.1, ih'.2]
    · simp [clauseWords, ih'.1, ih'.2]

theorem gAtom_value (env : GEnv) (loc : Loc) (ts : List GTok)
    (h : ∀ w r, ts = .word w :: r → (!fieldRoots.contains (splitAt '.' w).head! && w != "other" && !isSlot w) = true →
      matchCondition env.conditions (clauseWords ts).1 = none) :
    gAtom env loc ts = gValue env loc ts := by
  rcases ts with _ | ⟨t, r⟩
  · rw [gAtom]; intro _ _ h; simp at h
  · rcases t with w | o | n
    · rw [gAtom]
      by_cases hc : (!fieldRoots.contains (splitAt '.' w).head! && w != "other" && !isSlot w) = true
      · have := h w r rfl hc
        simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hc
        simp [hc, this]
      · simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, not_and] at hc
        split
        · rename_i hh; exact absurd hh (by simpa using hc)
        · rfl
    · rw [gAtom]; intro _ _ h; simp at h
    · rw [gAtom]; intro _ _ h; simp at h

theorem noStop_val (v : WVal) : NoStop v.toks := by
  intro o ho; cases v <;> simp [WVal.toks] at ho

theorem noStop_atom (x : WAtom) : NoStop x.toks := by
  intro o ho
  have hv := fun v (h : GTok.op o ∈ WVal.toks v) => noStop_val v o h
  cases x with
  | holds a => exact hv a ho
  | cmp op a b =>
    simp only [WAtom.toks, List.mem_append, List.mem_cons, GTok.op.injEq] at ho
    rcases ho with h | rfl | h
    · exact hv a h
    · cases op <;> simp [cmpText]
    · exact hv b h
  | mem a m => simp only [WAtom.toks, List.mem_append] at ho; rcases ho with h | h; exact hv a h; simp at h
  | bind a x => simp only [WAtom.toks, List.mem_append] at ho; rcases ho with h | h; exact hv a h; simp at h

theorem gAtom_atom (env : GEnv) (loc : Loc) (x : WAtom) (hx : x.Ok env) (rest : List GTok) (hr : Stops rest) :
    Eat.strip (gAtom env loc (x.toks ++ rest)) = .ok (x.sguard, rest) := by
  rw [gAtom_value]
  · exact gValue_atom env loc x hx rest hr
  intro w r hts hc
  rw [(clauseWords_append _ _ (noStop_atom x) hr).1]
  have hleft : ∃ more, x.toks = x.left.toks ++ more := by
    cases x <;> simp [WAtom.toks, WAtom.left]
  obtain ⟨more, hm⟩ := hleft
  have hok : x.left.Ok env := by cases x <;> simp_all [WAtom.Ok, WAtom.left]
  cases hl : x.left with
  | lit v => exact (hx.2 v hl).2
  | num n => rw [hm, hl] at hts; simp [WVal.toks] at hts
  | field b ps =>
    rw [hm, hl] at hts; simp [WVal.toks] at hts
    rw [← hts.1] at hc
    rw [root_fieldText] at hc
    simp at hc
  | var y =>
    rw [hl] at hok
    rw [hm, hl] at hts; simp [WVal.toks] at hts
    rw [← hts.1] at hc
    have := hok.2.2; simp [isVar] at this
    simp [this.1] at hc
  | other c ss =>
    rw [hm, hl] at hts; simp [WVal.toks] at hts
    rw [← hts.1] at hc; simp at hc

theorem clauseWords_words (ws : List String) : (clauseWords (ws.map GTok.word)).1 = ws := by
  induction ws with
  | nil => rw [List.map_nil, clauseWords_nil]
  | cons w ws ih =>
    obtain ⟨⟨ws', r, h⟩, e⟩ : ∃ p, clauseWords (ws.map GTok.word) = p := ⟨_, rfl⟩
    rw [e] at ih
    rw [List.map_cons, clauseWords, e]
    simp only at ih ⊢
    rw [ih]

theorem noStop_words (ws : List String) : NoStop (ws.map GTok.word) := by
  intro o ho; simp at ho

/-- A clause naming a condition reads as the condition's body, as
`expandCondition` reads it. -/
theorem gAtom_named (env : GEnv) (loc : Loc) (w : String) (ws : List String) (g : SGuard) (c : Condition)
    (slots : List (String × String))
    (hw : (!fieldRoots.contains (splitAt '.' w).head! && w != "other" && !isSlot w) = true)
    (hm : matchCondition env.conditions (w :: ws) = some (c, slots)) (he : expandCondition env c slots loc = .ok g)
    (rest : List GTok) (hr : Stops rest) :
    Eat.strip (gAtom env loc (.word w :: (ws.map GTok.word ++ rest))) = .ok (g, rest) := by
  have hcw := clauseWords_append _ _ (noStop_words (w :: ws)) hr
  rw [clauseWords_words] at hcw
  change (clauseWords (.word w :: (ws.map GTok.word ++ rest))).1 = w :: ws ∧
    (clauseWords (.word w :: (ws.map GTok.word ++ rest))).2.1 = rest at hcw
  obtain ⟨h, e⟩ : ∃ h, clauseWords (.word w :: (ws.map GTok.word ++ rest)) = (w :: ws, ⟨rest, h⟩) := by
    obtain ⟨⟨cw, after, ha⟩, e⟩ : ∃ p, clauseWords (.word w :: (ws.map GTok.word ++ rest)) = p := ⟨_, rfl⟩
    rw [e] at hcw
    simp only at hcw
    obtain ⟨rfl, rfl⟩ := hcw
    exact ⟨ha, e⟩
  rw [gAtom]
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hw
  have hroot : ¬ (splitAt '.' w).head! ∈ fieldRoots := by simpa using hw.1.1
  simp [hw, hroot, e, hm, he, Eat.strip, Functor.map, Except.map]

/-- A guard as written: an atom, a clause naming a condition (with the guard
its body reads as), `not`, or an `and` (`,`) or `or` (`|`) of two. -/
inductive WGuard where
  | atom (a : WAtom)
  | named (w : String) (ws : List String) (g : SGuard)
  | not (g : WGuard)
  | and (a b : WGuard)
  | or (a b : WGuard)

/-- A written guard's tokens where it stands after `not` (`lvl` 0), as one
of a `,` chain (1), or as one of a `|` chain (2). -/
def WGuard.toksAt : Nat → WGuard → List GTok
  | _, .atom a => a.toks
  | _, .named w ws _ => .word w :: ws.map .word
  | _, .not g => .word "not" :: g.toksAt 0
  | lvl, .and a b =>
    let inner := a.toksAt 1 ++ .op "," :: b.toksAt 0
    if 1 ≤ lvl then inner else .op "(" :: inner ++ [.op ")"]
  | lvl, .or a b =>
    let inner := a.toksAt 2 ++ .op "|" :: b.toksAt 1
    if 2 ≤ lvl then inner else .op "(" :: inner ++ [.op ")"]

/-- A written guard's tokens, standing alone. -/
def WGuard.toks (g : WGuard) : List GTok := g.toksAt 2

/-- What a written guard means. -/
def WGuard.sguard : WGuard → SGuard
  | .atom a => a.sguard
  | .named _ _ g => g
  | .not g => .not g.sguard
  | .and a b => .and a.sguard b.sguard
  | .or a b => .or a.sguard b.sguard

/-- A written guard the parser reads in `env` at `loc`: its atoms read, and
each named clause names a condition whose body reads as its guard. -/
def WGuard.Ok (env : GEnv) (loc : Loc) : WGuard → Prop
  | .atom a => a.Ok env
  | .named w ws g => (!fieldRoots.contains (splitAt '.' w).head! && w != "other" && !isSlot w) = true ∧
      w ≠ "not" ∧ ∃ c slots, matchCondition env.conditions (w :: ws) = some (c, slots) ∧
        expandCondition env c slots loc = .ok g
  | .not g => g.Ok env loc
  | .and a b | .or a b => a.Ok env loc ∧ b.Ok env loc

section Chains

variable (env : GEnv) (loc : Loc)

theorem gUnary_other (ts : List GTok) (h1 : ts.head? ≠ some (.word "not")) (h2 : ts.head? ≠ some (.op "(")) :
    gUnary env loc ts = gAtom env loc ts := by
  rw [gUnary] <;> (intro r hr; subst hr; simp_all)

theorem gUnary_not {ts r : List GTok} {x : SGuard} (h : Eat.strip (gUnary env loc ts) = .ok (x, r)) :
    Eat.strip (gUnary env loc (.word "not" :: ts)) = .ok (.not x, r) := by
  obtain ⟨hr, e⟩ := Eat.of_strip h
  rw [gUnary]
  simp only [bind, Except.bind, e]
  rfl

theorem gUnary_paren {ts r : List GTok} {x : SGuard} (h : Eat.strip (gDisj env loc ts) = .ok (x, .op ")" :: r)) :
    Eat.strip (gUnary env loc (.op "(" :: ts)) = .ok (x, r) := by
  obtain ⟨hr, e⟩ := Eat.of_strip h
  rw [gUnary]
  simp only [bind, Except.bind, e]
  rfl

theorem gConj_of_unary {ts r : List GTok} {x : SGuard} (h : Eat.strip (gUnary env loc ts) = .ok (x, r)) :
    Eat.strip (gConj env loc ts) = Eat.strip (gConjMore env loc x r) := by
  obtain ⟨hr, e⟩ := Eat.of_strip h
  rw [gConj]
  simp only [bind, Except.bind, e]
  rcases gConjMore env loc x r with _ | ⟨b, r', h'⟩ <;> rfl

theorem gDisj_of_conj {ts r : List GTok} {x : SGuard} (h : Eat.strip (gConj env loc ts) = .ok (x, r)) :
    Eat.strip (gDisj env loc ts) = Eat.strip (gDisjMore env loc x r) := by
  obtain ⟨hr, e⟩ := Eat.of_strip h
  rw [gDisj]
  simp only [bind, Except.bind, e]
  rcases gDisjMore env loc x r with _ | ⟨b, r', h'⟩ <;> rfl

theorem gConjMore_comma {ts r : List GTok} {out x : SGuard} (h : Eat.strip (gUnary env loc ts) = .ok (x, r)) :
    Eat.strip (gConjMore env loc out (.op "," :: ts)) = Eat.strip (gConjMore env loc (.and out x) r) := by
  obtain ⟨hr, e⟩ := Eat.of_strip h
  rw [gConjMore]
  simp only [bind, Except.bind, e]
  rcases gConjMore env loc (.and out x) r with _ | ⟨b, r', h'⟩ <;> rfl

theorem gDisjMore_bar {ts r : List GTok} {out x : SGuard} (h : Eat.strip (gConj env loc ts) = .ok (x, r)) :
    Eat.strip (gDisjMore env loc out (.op "|" :: ts)) = Eat.strip (gDisjMore env loc (.or out x) r) := by
  obtain ⟨hr, e⟩ := Eat.of_strip h
  rw [gDisjMore]
  simp only [bind, Except.bind, e]
  rcases gDisjMore env loc (.or out x) r with _ | ⟨b, r', h'⟩ <;> rfl

theorem gConjMore_stop (out : SGuard) (r : List GTok) (h : r.head? ≠ some (.op ",")) :
    Eat.strip (gConjMore env loc out r) = .ok (out, r) := by
  rw [gConjMore]
  · rfl
  · intro rest hr; subst hr; simp at h

theorem gDisjMore_stop (out : SGuard) (r : List GTok) (h : r.head? ≠ some (.op "|")) :
    Eat.strip (gDisjMore env loc out r) = .ok (out, r) := by
  rw [gDisjMore]
  · rfl
  · intro rest hr; subst hr; simp at h

theorem chains_of_unary {ts : List GTok} {x : SGuard}
    (U : ∀ rest, Stops rest → Eat.strip (gUnary env loc (ts ++ rest)) = .ok (x, rest)) :
    (∀ rest, Stops rest → Eat.strip (gConj env loc (ts ++ rest)) = Eat.strip (gConjMore env loc x rest)) ∧
    (∀ rest, Stops rest → rest.head? ≠ some (.op ",") →
      Eat.strip (gDisj env loc (ts ++ rest)) = Eat.strip (gDisjMore env loc x rest)) := by
  have C := fun rest hr => gConj_of_unary env loc (U rest hr)
  refine ⟨C, fun rest hr h => gDisj_of_conj env loc ?_⟩
  rw [C rest hr, gConjMore_stop env loc x rest h]

end Chains

theorem fieldText_ne_not (b : FieldBase) (ps : List Part) : fieldText b ps ≠ "not" := by
  intro h
  have := root_fieldText b ps
  rw [h] at this
  revert this; decide +kernel

/-- A written value starts with neither `not` nor `(`. -/
theorem val_head (env : GEnv) (v : WVal) (hv : v.Ok env) (hl : ∀ u, v = .lit u → litWord u ≠ "not") :
    ∃ t more, v.toks = t :: more ∧ t ≠ .word "not" ∧ t ≠ .op "(" := by
  cases v with
  | num n => exact ⟨_, [], rfl, by simp, by simp⟩
  | field b ps => exact ⟨_, [], rfl, by simpa using fieldText_ne_not b ps, by simp⟩
  | lit u => exact ⟨_, [], rfl, by simpa using hl u rfl, by simp⟩
  | var x =>
    refine ⟨_, [], rfl, ?_, by simp⟩
    intro h; simp only [GTok.word.injEq] at h; subst h
    revert hv; simp only [WVal.Ok]; decide +kernel
  | other c ss => exact ⟨_, _, rfl, by simp, by simp⟩

theorem atom_head (env : GEnv) (x : WAtom) (hx : x.Ok env) :
    ∃ t more, x.toks = t :: more ∧ t ≠ .word "not" ∧ t ≠ .op "(" := by
  have hok : x.left.Ok env := by cases x <;> simp_all [WAtom.Ok, WAtom.left]
  obtain ⟨t, more, e, h1, h2⟩ := val_head env x.left hok (fun u hu => (hx.2 u hu).1)
  obtain ⟨extra, hm⟩ : ∃ extra, x.toks = x.left.toks ++ extra := by
    cases x <;> simp [WAtom.toks, WAtom.left]
  exact ⟨t, more ++ extra, by rw [hm, e]; rfl, h1, h2⟩

section Reads

variable (env : GEnv) (loc : Loc)

theorem leaf_unary (g : WGuard) (hg : g.Ok env loc) (hl : ∀ a b, g ≠ .not a ∧ g ≠ .and a b ∧ g ≠ .or a b)
    (rest : List GTok) (hr : Stops rest) :
    Eat.strip (gUnary env loc (g.toksAt 0 ++ rest)) = .ok (g.sguard, rest) := by
  cases g with
  | atom x =>
    obtain ⟨t, more, e, h1, h2⟩ := atom_head env x hg
    simp only [WGuard.toksAt, WGuard.sguard]
    rw [gUnary_other env loc _ (by rw [e]; simpa using h1) (by rw [e]; simpa using h2)]
    exact gAtom_atom env loc x hg rest hr
  | named w ws g =>
    obtain ⟨hw, hn, c, slots, hm, he⟩ := hg
    simp only [WGuard.toksAt, WGuard.sguard, List.cons_append]
    rw [gUnary_other env loc _ (by simpa using hn) (by simp)]
    exact gAtom_named env loc w ws g c slots hw hm he rest hr
  | not a => exact absurd rfl (hl a a).1
  | and a b => exact absurd rfl (hl a b).2.1
  | or a b => exact absurd rfl (hl a b).2.2

/-- The parser reads a written guard's tokens, followed by nothing or `,`, `|`
or `)` and more, as the guard's meaning: after `not`, as a `,` chain going on
into what follows, and as a `|` chain going on into what follows unless that
is a `,`. -/
theorem greads (g : WGuard) (hg : g.Ok env loc) :
    (∀ rest, Stops rest → Eat.strip (gUnary env loc (g.toksAt 0 ++ rest)) = .ok (g.sguard, rest)) ∧
    (∀ rest, Stops rest → Eat.strip (gConj env loc (g.toksAt 1 ++ rest)) =
      Eat.strip (gConjMore env loc g.sguard rest)) ∧
    (∀ rest, Stops rest → rest.head? ≠ some (.op ",") →
      Eat.strip (gDisj env loc (g.toksAt 2 ++ rest)) = Eat.strip (gDisjMore env loc g.sguard rest)) := by
  have stop1 : ∀ more, Stops (.op "," :: more) := fun more => .inr ⟨_, _, rfl, .inl rfl⟩
  have stop2 : ∀ more, Stops (.op "|" :: more) := fun more => .inr ⟨_, _, rfl, .inr (.inl rfl)⟩
  have stop3 : ∀ more, Stops (.op ")" :: more) := fun more => .inr ⟨_, _, rfl, .inr (.inr rfl)⟩
  induction g with
  | not a iha =>
    obtain ⟨Ua, -, -⟩ := iha hg
    have U : ∀ rest, Stops rest → Eat.strip (gUnary env loc ((WGuard.not a).toksAt 0 ++ rest)) =
        .ok ((WGuard.not a).sguard, rest) := by
      intro rest hr
      simp only [WGuard.toksAt, WGuard.sguard, List.cons_append]
      exact gUnary_not env loc (Ua rest hr)
    have T : ∀ n, (WGuard.not a).toksAt n = (WGuard.not a).toksAt 0 := fun n => by simp [WGuard.toksAt]
    obtain ⟨C, D⟩ := chains_of_unary env loc U
    exact ⟨U, fun rest hr => by rw [T]; exact C rest hr, fun rest hr h => by rw [T]; exact D rest hr h⟩
  | and a b iha ihb =>
    obtain ⟨-, Ca, -⟩ := iha hg.1
    obtain ⟨Ub, -, -⟩ := ihb hg.2
    have C : ∀ rest, Stops rest → Eat.strip (gConj env loc ((WGuard.and a b).toksAt 1 ++ rest)) =
        Eat.strip (gConjMore env loc (WGuard.and a b).sguard rest) := by
      intro rest hr
      have : (WGuard.and a b).toksAt 1 ++ rest = a.toksAt 1 ++ (.op "," :: (b.toksAt 0 ++ rest)) := by
        simp [WGuard.toksAt]
      rw [this, Ca _ (stop1 _), gConjMore_comma env loc (Ub rest hr)]
      rfl
    have D : ∀ rest, Stops rest → rest.head? ≠ some (.op ",") →
        Eat.strip (gDisj env loc ((WGuard.and a b).toksAt 2 ++ rest)) =
          Eat.strip (gDisjMore env loc (WGuard.and a b).sguard rest) := by
      intro rest hr h
      apply gDisj_of_conj env loc
      have : (WGuard.and a b).toksAt 2 = (WGuard.and a b).toksAt 1 := by simp [WGuard.toksAt]
      rw [this, C rest hr, gConjMore_stop env loc _ rest h]
    refine ⟨fun rest hr => ?_, C, D⟩
    have : (WGuard.and a b).toksAt 0 ++ rest =
        .op "(" :: ((WGuard.and a b).toksAt 2 ++ .op ")" :: rest) := by
      simp [WGuard.toksAt]
    rw [this]
    apply gUnary_paren env loc
    rw [D _ (stop3 _) (by simp), gDisjMore_stop env loc _ _ (by simp)]
  | or a b iha ihb =>
    obtain ⟨-, -, Da⟩ := iha hg.1
    obtain ⟨-, Cb, -⟩ := ihb hg.2
    have D : ∀ rest, Stops rest → rest.head? ≠ some (.op ",") →
        Eat.strip (gDisj env loc ((WGuard.or a b).toksAt 2 ++ rest)) =
          Eat.strip (gDisjMore env loc (WGuard.or a b).sguard rest) := by
      intro rest hr h
      have : (WGuard.or a b).toksAt 2 ++ rest = a.toksAt 2 ++ (.op "|" :: (b.toksAt 1 ++ rest)) := by
        simp [WGuard.toksAt]
      rw [this, Da _ (stop2 _) (by simp),
        gDisjMore_bar env loc (by rw [Cb rest hr, gConjMore_stop env loc _ rest h])]
      rfl
    have U : ∀ rest, Stops rest → Eat.strip (gUnary env loc ((WGuard.or a b).toksAt 0 ++ rest)) =
        .ok ((WGuard.or a b).sguard, rest) := by
      intro rest hr
      have : (WGuard.or a b).toksAt 0 ++ rest =
          .op "(" :: ((WGuard.or a b).toksAt 2 ++ .op ")" :: rest) := by
        simp [WGuard.toksAt]
      rw [this]
      apply gUnary_paren env loc
      rw [D _ (stop3 _) (by simp), gDisjMore_stop env loc _ _ (by simp)]
    have : (WGuard.or a b).toksAt 1 = (WGuard.or a b).toksAt 0 := by simp [WGuard.toksAt]
    refine ⟨U, fun rest hr => ?_, D⟩
    rw [this]
    exact (chains_of_unary env loc U).1 rest hr
  | atom x =>
    have U := leaf_unary env loc _ hg (by simp)
    obtain ⟨C, D⟩ := chains_of_unary env loc U
    exact ⟨U, C, D⟩
  | named w ws g =>
    have U := leaf_unary env loc _ hg (by simp)
    obtain ⟨C, D⟩ := chains_of_unary env loc U
    exact ⟨U, C, D⟩

/-- The parser reads a written guard's tokens, followed by nothing or `)` and
more, as the guard's meaning, leaving what follows. -/
theorem gDisj_toks (g : WGuard) (hg : g.Ok env loc) (rest : List GTok)
    (hr : rest = [] ∨ ∃ more, rest = .op ")" :: more) :
    Eat.strip (gDisj env loc (g.toks ++ rest)) = .ok (g.sguard, rest) := by
  have hs : Stops rest := by
    rcases hr with rfl | ⟨more, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨_, _, rfl, .inr (.inr rfl)⟩
  rw [WGuard.toks, (greads env loc g hg).2.2 rest hs (by rcases hr with rfl | ⟨_, rfl⟩ <;> simp),
    gDisjMore_stop env loc _ rest (by rcases hr with rfl | ⟨_, rfl⟩ <;> simp)]

end Reads

/-! ### Guard text -/

/-- A guard token's characters. -/
def GTok.chars : GTok → List Char
  | .word s => s.toList
  | .op s => s.toList
  | .num n => natDigits n

/-- The operators a guard writes. -/
def guardOps : List String := [",", "|", "(", ")", "=", "!=", "<", "<=", ">", ">="]

/-- A guard token whose characters the tokenizer reads as it: a word of word
characters not starting with a digit, and only the operators there are. -/
def GTok.Lexable : GTok → Prop
  | .word s => ∃ c cs, s.toList = c :: cs ∧ isGuardWordChar c = true ∧ c.isDigit = false ∧
      ∀ d ∈ cs, isGuardWordChar d = true
  | .op s => s ∈ guardOps
  | .num _ => True

theorem natChars_digits (last : Bool) (ds : List Char) (h : ∀ d ∈ ds, d.isDigit = true) (hne : ds ≠ [] ∨ last = true) :
    natChars last ds = true := by
  induction ds generalizing last with
  | nil => simp only [natChars]; simpa using hne
  | cons d ds ih =>
    have hd := h d (by simp)
    have h_ : d ≠ '_' := by rintro rfl; revert hd; decide
    simp only [natChars, h_, ite_false, hd, ite_true]
    exact ih true (fun x hx => h x (by simp [hx])) (.inr rfl)

theorem foldl_congr_mem {α β : Type} (f g : α → β → α) (l : List β) (h : ∀ a b, b ∈ l → f a b = g a b)
    (init : α) : l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons b l ih =>
    simp only [List.foldl_cons, h init b (by simp)]
    exact ih (fun a c hc => h a c (by simp [hc])) _

theorem natOf_natDigits (n : Nat) : natOf? (String.ofList (natDigits n)) = some n := by
  have hall : ∀ d ∈ natDigits n, d.isDigit = true := fun d hd => by
    obtain ⟨k, hk, rfl⟩ := natDigits_mem n d hd; exact (digit_facts k hk).2.1
  have hnu : ∀ d ∈ natDigits n, d ≠ '_' := fun d hd h => by
    have := hall d hd; subst h; revert this; decide
  simp only [natOf?, String.toList_ofList, natChars_digits false _ hall (.inl (natDigits_ne_nil n)), ite_true]
  congr 1
  refine (foldl_congr_mem _ _ _ (fun a b hb => ?_) 0).trans (natDigits_value n)
  simp [hnu b hb]

theorem guard_digit_facts : ∀ d, d < 10 → isGuardWordChar (digitChar d) = true ∧ digitChar d ≠ '!' ∧
    digitChar d ≠ '=' := by decide

theorem gogo_nil (loc : Loc) (acc : List GTok) (f : Nat) : guardTokens.go loc [] acc f = .ok acc.reverse := by
  cases f <;> rfl

theorem ggo_token (loc : Loc) (t : GTok) (ht : t.Lexable) (next : List Char)
    (hn : ∀ x, next.head? = some x → x = ' ') (acc : List GTok) (f : Nat) :
    guardTokens.go loc (t.chars ++ next) acc (f + 1) = guardTokens.go loc next (t :: acc) f := by
  cases t with
  | word s =>
    obtain ⟨c, cs, hs, hc, hd, hcs⟩ := ht
    have n1 := ne_lit hc (x := ' ') (by decide)
    have n2 := ne_lit hc (x := '\t') (by decide)
    have n3 := ne_lit hc (x := '\r') (by decide)
    have n4 := ne_lit hc (x := '\n') (by decide)
    have n5 := ne_lit hc (x := ',') (by decide)
    have n6 := ne_lit hc (x := '(') (by decide)
    have n7 := ne_lit hc (x := ')') (by decide)
    have n8 := ne_lit hc (x := '|') (by decide)
    have n9 := ne_lit hc (x := '!') (by decide)
    have n10 := ne_lit hc (x := '<') (by decide)
    have n11 := ne_lit hc (x := '>') (by decide)
    have n12 := ne_lit hc (x := '=') (by decide)
    obtain ⟨h1, h2⟩ := stop_at (p := isGuardWordChar) (l := cs) (next := next) hcs
      (fun x hx => by rw [hn x hx]; decide)
    simp only [GTok.chars, hs, List.cons_append]
    simp [guardTokens.go, Char.isWhitespace, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, hc, hd, h1, h2, ← hs]
  | num n =>
    obtain ⟨d, ds, hd⟩ : ∃ d ds, natDigits n = d :: ds := by
      cases h : natDigits n with
      | nil => exact absurd h (natDigits_ne_nil n)
      | cons d ds => exact ⟨d, ds, rfl⟩
    obtain ⟨k, hk, rfl⟩ := natDigits_mem n d (by simp [hd])
    obtain ⟨-, -, w1, -, -, w2, w3, w4, w5, w6, w7⟩ := digit_facts k hk
    obtain ⟨g1, g2, g3⟩ := guard_digit_facts k hk
    have hdig : (digitChar k).isDigit = true := (digit_facts k hk).2.1
    have hds : ∀ a ∈ ds, isGuardWordChar a = true := by
      intro a ha
      obtain ⟨j, hj, rfl⟩ := natDigits_mem n a (by simp [hd, ha])
      exact (guard_digit_facts j hj).1
    obtain ⟨h1, h2⟩ := stop_at (p := isGuardWordChar) (l := ds) (next := next) hds
      (fun x hx => by rw [hn x hx]; decide)
    have hv : natOf? (String.ofList (digitChar k :: ds)) = some n := by rw [← hd]; exact natOf_natDigits n
    have hv' : natOf? (String.singleton (digitChar k) ++ String.ofList ds) = some n := by
      rw [← hv]; congr 1; simp [String.ofList_cons]
    simp only [GTok.chars, hd, List.cons_append]
    simp [guardTokens.go, w1, w2, w3, w4, w5, w6, w7, g2, g3, hdig, h1, h2, hv']
  | op s =>
    have hn' : ∀ more, next ≠ '=' :: more := by
      intro more h; subst h; have := hn '=' rfl; exact absurd this (by decide)
    simp only [GTok.Lexable, guardOps, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      cases next with
      | nil => simp [GTok.chars, guardTokens.go] <;> decide
      | cons x xs =>
        have := hn x rfl; subst this
        simp [GTok.chars, guardTokens.go] <;> decide

/-- Guard tokens as text: each token's characters, a space between two. -/
def gRenderChars : List GTok → List Char
  | [] => []
  | [t] => t.chars
  | t :: ts => t.chars ++ ' ' :: gRenderChars ts

/-- Guard tokens as text. -/
def gRender (ts : List GTok) : String := String.ofList (gRenderChars ts)

theorem GTok.chars_ne_nil (t : GTok) (ht : t.Lexable) : t.chars ≠ [] := by
  cases t with
  | word s => obtain ⟨c, cs, hs, -⟩ := ht; simp [GTok.chars, hs]
  | num n => exact natDigits_ne_nil n
  | op s =>
    simp only [GTok.Lexable, guardOps, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem ggo_space (loc : Loc) (cs : List Char) (acc : List GTok) (f : Nat) :
    guardTokens.go loc (' ' :: cs) acc (f + 1) = guardTokens.go loc cs acc f := by
  simp (config := { decide := true }) [guardTokens.go]

/-- The guard tokenizer reads printed tokens back, given fuel for their
characters. -/
theorem ggo_render (loc : Loc) (ts : List GTok) (hts : ∀ t ∈ ts, t.Lexable) (acc : List GTok) (f : Nat)
    (hf : (gRenderChars ts).length ≤ f) :
    guardTokens.go loc (gRenderChars ts) acc f = .ok (acc.reverse ++ ts) := by
  induction ts generalizing acc f with
  | nil => simp [gRenderChars, gogo_nil]
  | cons t ts ih =>
    have ht := hts t (by simp)
    have hne := t.chars_ne_nil ht
    cases ts with
    | nil =>
      obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by
        have : t.chars.length ≠ 0 := by simpa using hne
        simp [gRenderChars] at hf; omega⟩
      have := ggo_token loc t ht [] (by simp) acc f
      simp only [List.append_nil] at this
      simp [gRenderChars, this, gogo_nil]
    | cons t2 ts =>
      have hlen : t.chars.length ≠ 0 := by simpa using hne
      simp only [gRenderChars] at hf ⊢
      simp only [List.length_append, List.length_cons] at hf
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
      rw [ggo_token loc t ht _ (by simp) acc (g + 1), ggo_space]
      rw [ih (fun x hx => hts x (List.mem_cons_of_mem _ hx)) (t :: acc) g (by omega)]
      simp

/-- `guardTokens` reads printed guard tokens back. -/
theorem guardTokens_render (loc : Loc) (ts : List GTok) (hts : ∀ t ∈ ts, t.Lexable) :
    guardTokens (gRender ts) loc = .ok ts := by
  simp only [guardTokens, gRender, String.toList_ofList, String.length_ofList]
  rw [ggo_render loc ts hts [] _ (by omega)]
  simp

/-! ### `on` and `if` text -/

/-- A word, as text: some characters, none of them whitespace. -/
def PlainWord (w : String) : Prop := w.toList ≠ [] ∧ ∀ c ∈ w.toList, c.isWhitespace = false

/-- A word a clause can hold: some characters, none of them whitespace or `,`. -/
def ClauseWord (w : String) : Prop := w.toList ≠ [] ∧ ∀ c ∈ w.toList, c.isWhitespace = false ∧ c ≠ ','

theorem ClauseWord.plain {w : String} (h : ClauseWord w) : PlainWord w := ⟨h.1, fun c hc => (h.2 c hc).1⟩

/-- Words joined by a space start and end with a character of a word. -/
theorem joinAt_ends (ws : List String) (hne : ws ≠ []) (h : ∀ w ∈ ws, PlainWord w) :
    (∀ x, (joinAt ' ' ws).toList.head? = some x → x.isWhitespace = false) ∧
    (∀ x, (joinAt ' ' ws).toList.getLast? = some x → x.isWhitespace = false) := by
  induction ws with
  | nil => exact absurd rfl hne
  | cons w ws ih =>
    obtain ⟨hw, hc⟩ := h w (by simp)
    obtain ⟨c, cs, e⟩ : ∃ c cs, w.toList = c :: cs := by
      cases hh : w.toList with
      | nil => exact absurd hh hw
      | cons c cs => exact ⟨c, cs, rfl⟩
    cases ws with
    | nil =>
      simp only [joinAt, List.map_cons, List.map_nil, List.intercalate_singleton, String.toList_ofList]
      exact ⟨fun x hx => hc x (List.mem_of_head? hx), fun x hx => hc x (List.mem_of_getLast? hx)⟩
    | cons w2 ws =>
      obtain ⟨-, i2⟩ := ih (by simp) (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [joinAt, String.toList_ofList, List.map_cons] at i2 ⊢
      rw [List.intercalate_cons_cons]
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · rw [e] at hx; simp at hx; subst hx; exact hc _ (by simp [e])
      · have hR : [' '].intercalate (w2.toList :: List.map String.toList ws) ≠ [] := by
          obtain ⟨hw2, -⟩ := h w2 (by simp)
          cases ws <;> simp [List.intercalate_cons_cons, hw2]
        rw [List.append_assoc, List.getLast?_append] at hx
        cases hl : ([' '].intercalate (w2.toList :: List.map String.toList ws)).getLast? with
        | none => simp at hl; exact absurd hl hR
        | some y =>
          rw [List.getLast?_append, hl] at hx
          simp at hx; subst hx; exact i2 _ hl

theorem trim_space (cs : List Char) : trim (String.ofList (' ' :: cs)) = trim (String.ofList cs) := by
  simp only [trim, String.toList_ofList]
  congr 3

theorem trim_joinAt (ws : List String) (hne : ws ≠ []) (h : ∀ w ∈ ws, PlainWord w) :
    trim (joinAt ' ' ws) = joinAt ' ' ws := by
  obtain ⟨e1, e2⟩ := joinAt_ends ws hne h
  have := trim_of (joinAt ' ' ws).toList e1 e2
  simpa using this

theorem words_joinAt (ws : List String) (hne : ws ≠ []) (h : ∀ w ∈ ws, PlainWord w) :
    words (joinAt ' ' ws) = ws := by
  rw [words, splitAt_joinAt ' ' ws hne (fun w hw hs => absurd ((h w hw).2 ' ' hs) (by decide))]
  rw [List.filter_eq_self]
  intro w hw
  have := (h w hw).1
  simp only [decide_eq_true_eq, ne_eq]
  intro e; subst e; exact this rfl

theorem mem_joinAt {sep c : Char} {ws : List String} (h : c ∈ (joinAt sep ws).toList) :
    c = sep ∨ ∃ w ∈ ws, c ∈ w.toList := by
  induction ws with
  | nil => simp [joinAt] at h
  | cons w ws ih =>
    cases ws with
    | nil => simp [joinAt] at h; exact .inr ⟨w, by simp, h⟩
    | cons w2 ws =>
      simp only [joinAt, String.toList_ofList, List.map_cons, List.intercalate_cons_cons, List.mem_append,
        List.mem_singleton] at h ih
      rcases h with (h | h) | h
      · exact .inr ⟨w, by simp, h⟩
      · exact .inl h
      · rcases ih h with h | ⟨x, hx, hc⟩
        · exact .inl h
        · exact .inr ⟨x, List.mem_cons_of_mem _ hx, hc⟩

/-- A clause of an `on` or `if` as written: its words, after `not` if it is
negated, and the guard they read as: two words compared, or a condition's
body. -/
structure WClause where
  negated : Bool
  ws : List String
  g : SGuard

/-- A clause's words: `not` if it is negated, then the rest. -/
def WClause.words (cl : WClause) : List String := (if cl.negated then ["not"] else []) ++ cl.ws

/-- A clause's text: its words, a space between two. -/
def WClause.text (cl : WClause) : String := joinAt ' ' cl.words

/-- What a written clause means. -/
def WClause.sguard (cl : WClause) : SGuard := if cl.negated then .not cl.g else cl.g

/-- A written clause `parseClauses` reads in `env` at `loc`: words without
whitespace or `,`, a first word `not` only when negated, no names bound in an
`if`, and either a comparison of two words or a condition's words. -/
def WClause.Ok (env : GEnv) (loc : Loc) (rule : Bool) (cl : WClause) : Prop :=
  cl.ws ≠ [] ∧ (∀ w ∈ cl.ws, ClauseWord w) ∧ (cl.negated = false → cl.ws.head? ≠ some "not") ∧
  (rule = true → cl.g.binds.isEmpty = true) ∧
  ((∃ a op b o, cl.ws = [a, op, b] ∧ cmpOf op = some o ∧
      cl.g = .cmp o (.core (.lit (literalOf a))) (.core (.lit (literalOf b)))) ∨
   ((∀ a op b, cl.ws = [a, op, b] → cmpOf op = none) ∧
      ∃ c slots, matchCondition env.conditions cl.ws = some (c, slots) ∧ expandCondition env c slots loc = .ok cl.g))

/-- Written clauses as an `on` or `if` writes them: joined by `, `. -/
def clausesText : List WClause → String
  | [] => ""
  | cl :: cls => joinAt ',' (cl.text :: cls.map (fun c => String.ofList (' ' :: c.text.toList)))

/-- Clauses read together: the first, then each `and` the ones before, as
`parseClauses` joins them. -/
def andClauses (gs : List SGuard) : SGuard :=
  gs.foldl (fun acc g => if acc matches .yes then g else .and acc g) .yes

theorem WClause.words_ok (cl : WClause) (h1 : cl.ws ≠ []) (h2 : ∀ w ∈ cl.ws, ClauseWord w) :
    cl.words ≠ [] ∧ ∀ w ∈ cl.words, ClauseWord w := by
  refine ⟨by cases cl.negated <;> simp [WClause.words, h1], fun w hw => ?_⟩
  cases hn : cl.negated <;> simp [WClause.words, hn] at hw
  · exact h2 w hw
  · rcases hw with rfl | hw
    · refine ⟨by decide, ?_⟩; decide
    · exact h2 w hw

theorem WClause.text_facts (cl : WClause) (h1 : cl.ws ≠ []) (h2 : ∀ w ∈ cl.ws, ClauseWord w) :
    cl.text.toList ≠ [] ∧ ',' ∉ cl.text.toList ∧ trim cl.text = cl.text ∧
    trim (String.ofList (' ' :: cl.text.toList)) = cl.text := by
  obtain ⟨hne, hw⟩ := cl.words_ok h1 h2
  have tj : trim cl.text = cl.text := trim_joinAt _ hne (fun w h => (hw w h).plain)
  refine ⟨?_, fun hc => ?_, tj, by rw [trim_space]; simpa using tj⟩
  · obtain ⟨w, ws, e⟩ : ∃ w ws, cl.words = w :: ws := by
      cases h : cl.words with
      | nil => exact absurd h hne
      | cons w ws => exact ⟨w, ws, rfl⟩
    have := (hw w (by simp [e])).1
    cases ws <;> simp_all [WClause.text, joinAt, List.intercalate_cons_cons]
  · rcases mem_joinAt hc with h | ⟨w, hm, hc⟩
    · exact absurd h (by decide)
    · exact ((hw w hm).2 ',' hc).2 rfl

theorem foldlM_ok {α β : Type} {F : α → β → Parse α} (step : α → β → α) (l : List β)
    (hF : ∀ b ∈ l, ∀ a, F a b = .ok (step a b)) (init : α) : l.foldlM F init = .ok (l.foldl step init) := by
  induction l generalizing init with
  | nil => rfl
  | cons b l ih =>
    simp only [List.foldlM_cons, List.foldl_cons, hF b (by simp) init]
    exact ih (fun x hx => hF x (List.mem_cons_of_mem _ hx)) _

theorem parseClauses_text (env : GEnv) (loc : Loc) (rule : Bool) (cls : List WClause)
    (h : ∀ cl ∈ cls, cl.Ok env loc rule) :
    parseClauses env (clausesText cls) loc rule = .ok (andClauses (cls.map WClause.sguard)) := by
  have hsplit : ((splitAt ',' (clausesText cls)).map trim).filter (· ≠ "") = cls.map WClause.text := by
    cases cls with
    | nil => rfl
    | cons cl cls =>
      have tf := fun c (hc : c ∈ cl :: cls) => c.text_facts (h c hc).1 (h c hc).2.1
      rw [clausesText, splitAt_joinAt ',' _ (by simp)]
      · simp only [List.map_cons, List.map_map]
        rw [(tf cl (by simp)).2.2.1,
          List.map_congr_left (fun c hc => by simpa using (tf c (List.mem_cons_of_mem _ hc)).2.2.2),
          List.filter_eq_self]
        intro x hx
        simp only [List.mem_cons, List.mem_map] at hx
        have : x.toList ≠ [] := by
          rcases hx with rfl | ⟨c, hc, rfl⟩
          · exact (tf cl (by simp)).1
          · exact (tf c (List.mem_cons_of_mem _ hc)).1
        simpa [String.toList_eq_nil_iff] using this
      · intro x hx
        simp only [List.mem_cons, List.mem_map] at hx
        rcases hx with rfl | ⟨c, hc, rfl⟩
        · exact (tf cl (by simp)).2.1
        · simpa using (tf c (List.mem_cons_of_mem _ hc)).2.1
  simp only [parseClauses, hsplit, List.foldlM_map]
  refine (foldlM_ok (fun acc cl => if acc matches .yes then cl.sguard else .and acc cl.sguard) cls ?_ .yes).trans ?_
  · intro cl hcl acc
    obtain ⟨h1, h2, h3, h4, h5⟩ := h cl hcl
    obtain ⟨hne, hw⟩ := cl.words_ok h1 h2
    have hwords : words cl.text = cl.words := words_joinAt _ hne (fun w h => (hw w h).plain)
    simp only [hwords]
    rcases cl with ⟨neg, ws, g⟩
    simp only at h1 h2 h3 h4 h5 ⊢
    rcases h5 with ⟨a, op, b, o, rfl, ho, rfl⟩ | ⟨hno, c, slots, hm, he⟩
    · cases neg <;> cases rule <;>
        simp_all [WClause.words, WClause.sguard, SGuard.binds, Except.bind, bind, pure, Except.pure] <;>
        cases acc <;> rfl
    · have hb : rule = true → g.binds.isEmpty = true := h4
      rcases ws with _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, rest⟩⟩⟩⟩
      · exact absurd rfl h1
      all_goals
        cases neg <;> cases rule <;>
          simp_all [WClause.words, WClause.sguard, parseClauses.clauseGuard, Except.bind, bind, pure, Except.pure] <;>
          cases acc <;> rfl
  · simp [andClauses, List.foldl_map]

/-! ### Condition bodies -/

/-- A body token with a slot word replaced by `sub` of its value. -/
def slotPiece (slots : List (String × String)) (sub : String → List GTok) : GTok → List GTok
  | .word w => match slots.lookup w with
    | some v => sub v
    | none => [.word w]
  | t => [t]

/-- A body's tokens with each slot word replaced by `sub` of its value. -/
def fillSlots (slots : List (String × String)) (sub : String → List GTok) (ts : List GTok) : List GTok :=
  ts.flatMap (slotPiece slots sub)

theorem forIn_append {F : GTok → List GTok → Parse (ForInStep (List GTok))} (piece : GTok → List GTok)
    (ts : List GTok) (hF : ∀ t ∈ ts, ∀ a, F t a = .ok (.yield (a ++ piece t))) (acc : List GTok) :
    forIn ts acc F = .ok (acc ++ ts.flatMap piece) := by
  induction ts generalizing acc with
  | nil => simp [forIn, ForIn.forIn, pure, Except.pure]
  | cons t ts ih =>
    rw [List.forIn_cons, hF t (by simp) acc]
    simp only [bind, Except.bind]
    rw [ih (fun x hx => hF x (List.mem_cons_of_mem _ hx))]
    simp

theorem GTok.head_ws (t : GTok) (ht : t.Lexable) : ∃ x xs, t.chars = x :: xs ∧ x.isWhitespace = false := by
  cases t with
  | word s =>
    obtain ⟨c, cs, hs, hc, -⟩ := ht
    exact ⟨c, cs, by simp [GTok.chars, hs], not_ws hc (by decide) (by decide) (by decide) (by decide)⟩
  | num n =>
    obtain ⟨d, ds, hd⟩ : ∃ d ds, natDigits n = d :: ds := by
      cases h : natDigits n with
      | nil => exact absurd h (natDigits_ne_nil n)
      | cons d ds => exact ⟨d, ds, rfl⟩
    obtain ⟨k, hk, rfl⟩ := natDigits_mem n d (by simp [hd])
    exact ⟨_, ds, hd, (digit_facts k hk).2.2.1⟩
  | op s =>
    simp only [GTok.Lexable, guardOps, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl, by decide⟩

theorem dropWhile_nil_all {p : Char → Bool} {l : List Char} (h : l.dropWhile p = []) : ∀ x ∈ l, p x = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases ha : p a = true
    · simp only [List.dropWhile, ha] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha
      · exact ih h x hx
    · simp [List.dropWhile, ha] at h

theorem trim_gRender_ne (ts : List GTok) (hts : ∀ t ∈ ts, t.Lexable) (hne : ts ≠ []) :
    (trim (gRender ts)).isEmpty = false := by
  obtain ⟨t, rest, rfl⟩ : ∃ t rest, ts = t :: rest := by
    cases ts with
    | nil => exact absurd rfl hne
    | cons t rest => exact ⟨t, rest, rfl⟩
  obtain ⟨x, xs, e, hx⟩ := t.head_ws (hts t (by simp))
  obtain ⟨tail, ht⟩ : ∃ tail, gRenderChars (t :: rest) = x :: tail := by
    cases rest <;> simp [gRenderChars, e]
  have h1 : (x :: tail).dropWhile Char.isWhitespace = x :: tail := by simp [List.dropWhile, hx]
  have h2 : ((x :: tail).reverse.dropWhile Char.isWhitespace) ≠ [] := by
    intro h
    have := dropWhile_nil_all h x (by simp)
    rw [hx] at this; exact absurd this (by decide)
  simp only [trim, gRender, String.toList_ofList, ht, h1]
  rw [Bool.eq_false_iff]
  intro h
  rw [String.isEmpty_iff] at h
  have := congrArg String.toList h
  simp only [String.toList_ofList] at this
  exact h2 (by simpa using this)

/-- `expandCondition` reads a condition whose body is printed tokens, with
its slots filled, as the written guard they print. -/
theorem expandCondition_text (env : GEnv) (c : Condition) (slots : List (String × String)) (loc : Loc)
    (ts : List GTok) (sub : String → List GTok) (g : WGuard) (hd : env.depth ≤ 16)
    (hts : ∀ t ∈ ts, t.Lexable) (hne : ts ≠ []) (hbody : c.body = gRender ts)
    (hv : ∀ w v, slots.lookup w = some v → guardTokens v loc = .ok (sub v))
    (hg : fillSlots slots sub ts = g.toks) (hok : g.Ok { env with depth := env.depth + 1 } c.loc) :
    expandCondition env c slots loc = .ok g.sguard := by
  rw [expandCondition]
  simp only [show ¬ env.depth > 16 by omega, dite_false, hbody, trim_gRender_ne ts hts hne,
    Bool.false_eq_true, ite_false, guardTokens_render _ ts hts, bind, Except.bind]
  rw [forIn_append (slotPiece slots sub) ts ?_ []]
  · have hs := gDisj_toks { env with depth := env.depth + 1 } c.loc g hok [] (.inl rfl)
    rw [List.append_nil] at hs
    obtain ⟨h, e⟩ := Eat.of_strip hs
    simp only [List.nil_append]
    rw [show ts.flatMap (slotPiece slots sub) = g.toks from hg, e]
    rfl
  · intro t _ a
    cases t with
    | word w =>
      cases hl : slots.lookup w with
      | none => simp [hl, slotPiece, pure, Except.pure]
      | some v => simp [hl, slotPiece, hv w v hl, pure, Except.pure]
    | _ => simp [slotPiece, pure, Except.pure]

end Bid.Surface
