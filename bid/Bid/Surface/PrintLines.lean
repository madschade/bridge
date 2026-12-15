import Bid.Surface.PrintGuard

/-!
Lines as written, printed, and read back. `WLine` is a line's text and the
lines under it; `linesOf` prints written lines a line each, two spaces deeper
a level, and `nodesOf` gives the nodes they are, each with its line number
and indent. A line's text has no `#` or line break and no whitespace at
either end, and a line that takes prose has none under it. Proved:
`readNodes` reads the printed lines, joined by line breaks, as those nodes
(`readNodes_lines`).

The reader closes a line only when a line as shallow or shallower comes;
`TreeReads` and `ForestReads` say what reading printed lines does to what is
still open, by what closing it to each depth gives.
-/

namespace Bid.Surface

/-- A closed node added as the latest child of the innermost open line, or as
the latest top-level node. -/
def addChild : List Open × List Node → Node → List Open × List Node
  | (top :: rest, r), n => ({ top with children := n :: top.children } :: rest, r)
  | ([], r), n => ([], n :: r)

theorem closeTo_nil (i : Nat) (r : List Node) : closeTo i [] r = ([], r) := by rw [closeTo]

theorem closeTo_lt (i : Nat) (top : Open) (rest : List Open) (r : List Node) (h : top.indent < i) :
    closeTo i (top :: rest) r = (top :: rest, r) := by
  rw [closeTo.eq_def]; simp [show ¬ top.indent ≥ i by omega]

theorem closeTo_ge (i : Nat) (top : Open) (rest : List Open) (r : List Node) (h : i ≤ top.indent) :
    closeTo i (top :: rest) r = closeTo i (addChild (rest, r) top.close).1 (addChild (rest, r) top.close).2 := by
  rw [closeTo.eq_def]; cases rest <;> simp [h, addChild]

/-- Indents from the innermost open line outward, each less than the one before. -/
def Falling : List Open → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => b.indent < a.indent ∧ Falling (b :: rest)

theorem falling_tail {a : Open} {rest : List Open} (h : Falling (a :: rest)) : Falling rest := by
  cases rest with
  | nil => trivial
  | cons b rest => exact h.2

theorem addChild_indents (s : List Open) (r : List Node) (n : Node) :
    (addChild (s, r) n).1.map Open.indent = s.map Open.indent := by
  cases s <;> simp [addChild]

theorem falling_of_indents {s t : List Open} (e : s.map Open.indent = t.map Open.indent) (h : Falling t) :
    Falling s := by
  induction s generalizing t with
  | nil => trivial
  | cons a s ih =>
    rcases t with _ | ⟨b, t⟩
    · simp at e
    · simp only [List.map_cons, List.cons.injEq] at e
      rcases s with _ | ⟨a2, s⟩
      · trivial
      · rcases t with _ | ⟨b2, t⟩
        · simp at e
        · simp only [List.map_cons, List.cons.injEq] at e
          refine ⟨by rw [e.1, e.2.1]; exact h.1, ih (t := b2 :: t) (by simp [e.2.1, e.2.2]) h.2⟩

/-- What `closeTo` leaves is falling if it was, and its innermost line is
indented less than `i`. -/
theorem closeTo_facts (i : Nat) : ∀ (s : List Open) (r : List Node), Falling s →
    Falling (closeTo i s r).1 ∧ ∀ top rest, (closeTo i s r).1 = top :: rest → top.indent < i := by
  intro s
  induction h : s.length using Nat.strongRecOn generalizing s with
  | ind n ih =>
    intro r hf
    rcases s with _ | ⟨top, rest⟩
    · simp [closeTo_nil, Falling]
    · by_cases hi : i ≤ top.indent
      · rw [closeTo_ge i top rest r hi]
        apply ih (addChild (rest, r) top.close).1.length
        · rw [← h]
          have := congrArg List.length (addChild_indents rest r top.close)
          simp at this; simp [this]
        · rfl
        · exact falling_of_indents (addChild_indents rest r top.close) (falling_tail hf)
      · rw [closeTo_lt i top rest r (by omega)]
        exact ⟨hf, fun t rs e => by simp at e; rw [← e.1]; omega⟩

/-- Closing to `j`, then to `i` no deeper, is closing to `i`. -/
theorem closeTo_closeTo (i j : Nat) (hij : i ≤ j) : ∀ (s : List Open) (r : List Node),
    closeTo i (closeTo j s r).1 (closeTo j s r).2 = closeTo i s r := by
  intro s
  induction h : s.length using Nat.strongRecOn generalizing s with
  | ind n ih =>
    intro r
    rcases s with _ | ⟨top, rest⟩
    · simp [closeTo_nil]
    · by_cases hj : j ≤ top.indent
      · rw [closeTo_ge j top rest r hj, closeTo_ge i top rest r (by omega)]
        apply ih (addChild (rest, r) top.close).1.length
        · rw [← h]
          have := congrArg List.length (addChild_indents rest r top.close)
          simp at this; simp [this]
        · rfl
      · rw [closeTo_lt j top rest r (by omega)]

/-- A line's text as written: some characters, the first and last not
whitespace, no `#` and no line break. -/
def LineOk (t : String) : Prop :=
  t.toList ≠ [] ∧ (∀ x, t.toList.head? = some x → x.isWhitespace = false) ∧
  (∀ x, t.toList.getLast? = some x → x.isWhitespace = false) ∧ '#' ∉ t.toList ∧ '\n' ∉ t.toList

/-- A line at depth `d`: two spaces a level, then its text. -/
def lineAt (d : Nat) (t : String) : String := String.ofList (List.replicate (2 * d) ' ' ++ t.toList)

theorem strip_fold (cs acc : List Char) (q : Bool) (h : '#' ∉ cs) :
    ∃ q', cs.foldl (fun (st : List Char × Bool × Bool) ch =>
        let (acc, quoted, done) := st
        if done then (acc, quoted, done)
        else if ch == '#' && !quoted then (acc, quoted, true)
        else (ch :: acc, if ch == '"' then !quoted else quoted, done)) (acc, q, false) =
      (cs.reverse ++ acc, q', false) := by
  induction cs generalizing acc q with
  | nil => exact ⟨q, rfl⟩
  | cons c cs ih =>
    have hc : c ≠ '#' := fun e => h (e ▸ List.mem_cons_self)
    obtain ⟨q', e⟩ := ih (c :: acc) (if c == '"' then !q else q) (fun m => h (List.mem_cons_of_mem _ m))
    refine ⟨q', ?_⟩
    simp only [List.foldl_cons]
    simpa [hc] using e

theorem stripComment_of (s : String) (h : '#' ∉ s.toList) : stripComment s = trimEnd s := by
  obtain ⟨q, e⟩ := strip_fold s.toList [] false h
  simp only [stripComment]
  rw [e]
  simp

theorem dropWhile_spaces (n : Nat) (l : List Char) :
    (List.replicate n ' ' ++ l).dropWhile Char.isWhitespace = l.dropWhile Char.isWhitespace := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

theorem lineAt_facts (d : Nat) (t : String) (ht : LineOk t) :
    stripComment (lineAt d t) = lineAt d t ∧ trim (lineAt d t) = t ∧
    ((lineAt d t).toList.takeWhile (· == ' ')).length = 2 * d := by
  obtain ⟨hne, h1, h2, h3, -⟩ := ht
  obtain ⟨c, cs, e⟩ : ∃ c cs, t.toList = c :: cs := by
    cases hh : t.toList with
    | nil => exact absurd hh hne
    | cons c cs => exact ⟨c, cs, rfl⟩
  have hc := h1 c (by simp [e])
  have hsp : ∀ x ∈ List.replicate (2 * d) ' ', x = ' ' := fun x hx => (List.mem_replicate.mp hx).2
  have hcs : c ≠ ' ' := by rintro rfl; revert hc; decide
  have hnohash : '#' ∉ (lineAt d t).toList := by
    simp only [lineAt, String.toList_ofList, List.mem_append, not_or]
    exact ⟨fun hm => by have := hsp _ hm; revert this; decide, h3⟩
  have hlast : (t.toList.reverse.dropWhile Char.isWhitespace) = t.toList.reverse := by
    cases hr : t.toList.reverse with
    | nil => exact absurd (List.reverse_eq_nil_iff.mp hr) hne
    | cons x xs =>
      have : t.toList.getLast? = some x := by rw [← List.head?_reverse, hr]; rfl
      simp [List.dropWhile, h2 x this]
  have hend : trimEnd (lineAt d t) = lineAt d t := by
    simp only [trimEnd, lineAt, String.toList_ofList, List.reverse_append]
    rw [List.dropWhile_append, hlast]
    simp [hne]
  have hdrop : (List.replicate (2 * d) ' ' ++ t.toList).dropWhile Char.isWhitespace = t.toList := by
    rw [dropWhile_spaces, e]; simp [List.dropWhile, hc]
  have htake : ((List.replicate (2 * d) ' ' ++ t.toList).takeWhile (· == ' ')) = List.replicate (2 * d) ' ' := by
    rw [List.takeWhile_append_of_pos (fun x hx => by simp [hsp x hx]), e]
    have : (c == ' ') = false := by simpa using hcs
    simp [List.takeWhile, this]
  refine ⟨by rw [stripComment_of _ hnohash, hend], ?_, ?_⟩
  · simp only [trim, lineAt, String.toList_ofList, hdrop, hlast, List.reverse_reverse]
    simp
  · simp only [lineAt, String.toList_ofList, htake, List.length_replicate]

/-- A printed line opens a line at its depth, once the open lines as deep or
deeper close, unless the innermost open line, shallower, takes prose. -/
theorem readLine_line (file : String) (st : ReadState) (d : Nat) (t : String) (ht : LineOk t)
    (hno : ∀ top rest, st.stack = top :: rest → top.indent < 2 * d → takesProse top.text = false) :
    readLine file st (lineAt d t) =
      ⟨⟨t, ⟨file, st.line + 1⟩, 2 * d, []⟩ :: (closeTo (2 * d) st.stack st.roots).1,
        (closeTo (2 * d) st.stack st.roots).2, st.line + 1⟩ := by
  obtain ⟨f1, f2, f3⟩ := lineAt_facts d t ht
  have hne : t.isEmpty = false := by
    rw [Bool.eq_false_iff]; intro h; rw [String.isEmpty_iff] at h; subst h; exact ht.1 (by simp)
  unfold readLine
  simp only [f1, f2, f3, hne, Bool.false_eq_true, ite_false]
  rcases hs : st.stack with _ | ⟨top, rest⟩
  · rfl
  · simp only
    by_cases hi : top.indent < 2 * d
    · simp [hi, hno top rest hs hi]
    · simp [show ¬ 2 * d > top.indent by omega]

/-- Nodes added in order, each as the latest child or top-level node. -/
def addChildren (p : List Open × List Node) (ns : List Node) : List Open × List Node := ns.foldl addChild p

theorem addChildren_open (o : Open) (s : List Open) (r : List Node) (ns : List Node) :
    addChildren (o :: s, r) ns = ({ o with children := ns.reverse ++ o.children } :: s, r) := by
  induction ns generalizing o with
  | nil => simp [addChildren]
  | cons n ns ih =>
    simp only [addChildren, List.foldl_cons, addChild] at ih ⊢
    rw [ih]; simp

theorem addChildren_nil_stack (r : List Node) (ns : List Node) : addChildren ([], r) ns = ([], ns.reverse ++ r) := by
  induction ns generalizing r with
  | nil => simp [addChildren]
  | cons n ns ih =>
    simp only [addChildren, List.foldl_cons, addChild] at ih ⊢
    rw [ih]; simp

/-- `closeTo` leaves a stack alone whose innermost line is shallower than `i`. -/
theorem closeTo_id (i : Nat) (s : List Open) (r : List Node) (h : ∀ top rest, s = top :: rest → top.indent < i) :
    closeTo i s r = (s, r) := by
  rcases s with _ | ⟨top, rest⟩
  · exact closeTo_nil i r
  · exact closeTo_lt i top rest r (h top rest rfl)

/-- Lines as written: each line's text and the lines under it. -/
inductive WLine where
  | mk (text : String) (children : List WLine)

mutual
/-- A written line and those under it, as text lines, at depth `d`. -/
def WLine.lines (d : Nat) : WLine → List String
  | .mk t cs => lineAt d t :: linesOf (d + 1) cs
/-- Written lines, one after another, as text lines at depth `d`. -/
def linesOf (d : Nat) : List WLine → List String
  | [] => []
  | w :: ws => w.lines d ++ linesOf d ws
end

mutual
/-- The node a written line reads as at depth `d`, its text on line `n` of `file`. -/
def WLine.node (file : String) (d n : Nat) : WLine → Node
  | .mk t cs => .mk t ⟨file, n⟩ (2 * d) (nodesOf file (d + 1) (n + 1) cs)
/-- The nodes written lines read as, the first on line `n`. -/
def nodesOf (file : String) (d n : Nat) : List WLine → List Node
  | [] => []
  | w :: ws => w.node file d n :: nodesOf file d (n + (w.lines d).length) ws
end

mutual
/-- A written line the reader reads as written: its text a line's, and no
lines under one that takes prose. -/
def WLine.Ok : WLine → Prop
  | .mk t cs => LineOk t ∧ (cs ≠ [] → takesProse t = false) ∧ allOk cs
/-- Every written line is `Ok`. -/
def allOk : List WLine → Prop
  | [] => True
  | w :: ws => w.Ok ∧ allOk ws
end

/-- What reading a written line's text lines does. -/
def TreeReads (file : String) (w : WLine) (d : Nat) (st : ReadState) : Prop :=
  let st' := (w.lines d).foldl (readLine file) st
  st'.line = st.line + (w.lines d).length ∧ Falling st'.stack ∧
  (∃ top rest, st'.stack = top :: rest ∧ 2 * d ≤ top.indent) ∧
  ∀ i ≤ 2 * d, closeTo i st'.stack st'.roots =
    closeTo i (addChild (closeTo (2 * d) st.stack st.roots) (w.node file d (st.line + 1))).1
      (addChild (closeTo (2 * d) st.stack st.roots) (w.node file d (st.line + 1))).2

/-- What reading written lines' text lines does. -/
def ForestReads (file : String) (ws : List WLine) (d : Nat) (st : ReadState) : Prop :=
  let st' := (linesOf d ws).foldl (readLine file) st
  st'.line = st.line + (linesOf d ws).length ∧ Falling st'.stack ∧
  (ws ≠ [] → ∃ top rest, st'.stack = top :: rest ∧ 2 * d ≤ top.indent) ∧
  ∀ i ≤ 2 * d, closeTo i st'.stack st'.roots =
    closeTo i (addChildren (closeTo (2 * d) st.stack st.roots) (nodesOf file d (st.line + 1) ws)).1
      (addChildren (closeTo (2 * d) st.stack st.roots) (nodesOf file d (st.line + 1) ws)).2

/-- No prose-taking open line shallower than depth `d` is innermost. -/
def NoProse (st : ReadState) (d : Nat) : Prop :=
  ∀ top rest, st.stack = top :: rest → top.indent < 2 * d → takesProse top.text = false

theorem addChild_top {s : List Open} {r : List Node} {n : Node} {top : Open} {rest : List Open}
    (h : (addChild (s, r) n).1 = top :: rest) : ∃ top0 rest0, s = top0 :: rest0 ∧ top.indent = top0.indent := by
  rcases s with _ | ⟨t0, r0⟩
  · simp [addChild] at h
  · simp only [addChild, List.cons.injEq] at h
    exact ⟨t0, r0, rfl, by rw [← h.1]⟩

mutual
theorem tree_reads (file : String) : ∀ (w : WLine) (d : Nat) (st : ReadState), w.Ok → Falling st.stack →
    NoProse st d → TreeReads file w d st
  | .mk t cs, d, st, hw, hf, hp => by
    obtain ⟨ht, hcs, hok⟩ := hw
    obtain ⟨cf, ct⟩ := closeTo_facts (2 * d) st.stack st.roots hf
    rcases hc : closeTo (2 * d) st.stack st.roots with ⟨S1, R1⟩
    rw [hc] at cf ct
    simp only at cf ct
    let o : Open := ⟨t, ⟨file, st.line + 1⟩, 2 * d, []⟩
    have hst1 : readLine file st (lineAt d t) = ⟨o :: S1, R1, st.line + 1⟩ := by
      rw [readLine_line file st d t ht hp, hc]
    have hf1 : Falling (o :: S1) := by
      rcases hs : S1 with _ | ⟨b, rest⟩
      · trivial
      · rw [hs] at cf; exact ⟨ct b rest hs, cf⟩
    have hp1 : cs ≠ [] → NoProse ⟨o :: S1, R1, st.line + 1⟩ (d + 1) := by
      intro hne top rest e _
      simp only [List.cons.injEq] at e
      rw [← e.1]
      exact hcs hne
    have hfo := forest_reads file cs (d + 1) ⟨o :: S1, R1, st.line + 1⟩ hok hf1 hp1
    unfold ForestReads at hfo
    obtain ⟨l1, l2, l3, l4⟩ := hfo
    unfold TreeReads
    have e1 : (WLine.mk t cs).lines d = lineAt d t :: linesOf (d + 1) cs := by rw [WLine.lines]
    rw [e1, List.foldl_cons, hst1, List.length_cons]
    simp only at l1
    refine ⟨by rw [l1]; omega, l2, ?_, ?_⟩
    · rcases cs with _ | ⟨c, cs'⟩
      · exact ⟨o, S1, rfl, Nat.le_refl _⟩
      · obtain ⟨top, rest, e, hi⟩ := l3 (by simp)
        exact ⟨top, rest, e, by omega⟩
    · intro i hi
      rw [hc, l4 i (by omega), closeTo_id (2 * (d + 1)) (o :: S1) R1 (fun top rest e => by
        simp only [List.cons.injEq] at e; rw [← e.1]; show 2 * d < 2 * (d + 1); omega)]
      simp only
      rw [addChildren_open, closeTo_ge i _ S1 R1 (by show i ≤ 2 * d; omega)]
      simp [Open.close, WLine.node, o]
termination_by w => sizeOf w
decreasing_by simp only [WLine.mk.sizeOf_spec]; omega

theorem forest_reads (file : String) : ∀ (ws : List WLine) (d : Nat) (st : ReadState), allOk ws →
    Falling st.stack → (ws ≠ [] → NoProse st d) → ForestReads file ws d st
  | [], d, st, _, hf, _ => by
    unfold ForestReads
    simp only [linesOf, List.foldl_nil, List.length_nil, Nat.add_zero, nodesOf, addChildren]
    refine ⟨by simp, hf, by simp, fun i hi => (closeTo_closeTo i (2 * d) hi st.stack st.roots).symm⟩
  | w :: ws, d, st, hok, hf, hp => by
    obtain ⟨hw, hws⟩ := hok
    have ht := tree_reads file w d st hw hf (hp (by simp))
    unfold TreeReads at ht
    obtain ⟨t1, t2, ⟨top, rest, t3, t3'⟩, t4⟩ := ht
    have hp' : ws ≠ [] → NoProse ((w.lines d).foldl (readLine file) st) d := by
      intro _ top' rest' e hlt
      rw [t3] at e; simp only [List.cons.injEq] at e; rw [← e.1] at hlt; omega
    have hf' := forest_reads file ws d _ hws t2 hp'
    unfold ForestReads at hf' ⊢
    simp only [linesOf, List.foldl_append, List.length_append]
    obtain ⟨f1, f2, f3, f4⟩ := hf'
    refine ⟨by rw [f1, t1]; omega, f2, fun _ => ?_, ?_⟩
    · rcases ws with _ | ⟨w2, ws'⟩
      · exact ⟨top, rest, by simpa [linesOf] using t3, t3'⟩
      · exact f3 (by simp)
    · intro i hi
      obtain ⟨cf, ct⟩ := closeTo_facts (2 * d) st.stack st.roots hf
      have hmid : closeTo (2 * d) ((w.lines d).foldl (readLine file) st).stack
          ((w.lines d).foldl (readLine file) st).roots =
          addChild (closeTo (2 * d) st.stack st.roots) (w.node file d (st.line + 1)) := by
        rw [t4 (2 * d) (Nat.le_refl _)]
        apply closeTo_id
        intro top' rest' e
        obtain ⟨t0, r0, e0, hi0⟩ := addChild_top e
        rw [hi0]; exact ct t0 r0 e0
      rw [f4 i hi, hmid, t1]
      simp only [nodesOf, addChildren, List.foldl_cons]
      rw [show st.line + (w.lines d).length + 1 = st.line + 1 + (w.lines d).length by omega]
termination_by ws => sizeOf ws
decreasing_by all_goals (simp only [List.cons.sizeOf_spec]; omega)
end

theorem lineAt_noBreak (d : Nat) (t : String) (ht : LineOk t) : '\n' ∉ (lineAt d t).toList := by
  simp only [lineAt, String.toList_ofList, List.mem_append, not_or]
  exact ⟨fun hm => by have := (List.mem_replicate.mp hm).2; revert this; decide, ht.2.2.2.2⟩

mutual
theorem tree_noBreak : ∀ (w : WLine) (d : Nat), w.Ok → ∀ l ∈ w.lines d, '\n' ∉ l.toList
  | .mk t cs, d, hw, l, hl => by
    rw [WLine.lines, List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact lineAt_noBreak d t hw.1
    · exact forest_noBreak cs (d + 1) hw.2.2 l hl
termination_by w => sizeOf w
decreasing_by simp only [WLine.mk.sizeOf_spec]; omega

theorem forest_noBreak : ∀ (ws : List WLine) (d : Nat), allOk ws → ∀ l ∈ linesOf d ws, '\n' ∉ l.toList
  | [], _, _, l, hl => by simp [linesOf] at hl
  | w :: ws, d, hok, l, hl => by
    rw [linesOf, List.mem_append] at hl
    rcases hl with hl | hl
    · exact tree_noBreak w d hok.1 l hl
    · exact forest_noBreak ws d hok.2 l hl
termination_by ws => sizeOf ws
decreasing_by all_goals (simp only [List.cons.sizeOf_spec]; omega)
end

theorem linesOf_ne_nil (d : Nat) (w : WLine) (ws : List WLine) : linesOf d (w :: ws) ≠ [] := by
  rcases w with ⟨t, cs⟩
  simp [linesOf, WLine.lines]

/-- `readNodes` reads written lines, printed a line each, two spaces deeper a
level, as the nodes they are, each with its line number and indent. -/
theorem readNodes_lines (file : String) (ws : List WLine) (h : allOk ws) :
    readNodes (joinAt '\n' (linesOf 0 ws)) file = nodesOf file 0 1 ws := by
  rcases ws with _ | ⟨w, ws'⟩
  · simp [linesOf, nodesOf, joinAt, readNodes, splitAt, cutAt, readLine, stripComment, trimEnd, trim,
      closeTo_nil]
  · have F := forest_reads file (w :: ws') 0 ⟨[], [], 0⟩ h trivial
      (fun _ top rest e => by simp at e)
    unfold ForestReads at F
    obtain ⟨-, -, -, f4⟩ := F
    unfold readNodes
    rw [splitAt_joinAt '\n' _ (linesOf_ne_nil 0 w ws') (forest_noBreak _ 0 h)]
    simp only
    rw [f4 0 (Nat.le_refl _), closeTo_nil, addChildren_nil_stack, closeTo_nil]
    simp

end Bid.Surface
