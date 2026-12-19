import Bid.Build.GraphLemmas

/-!
The graph's nodes proved: every node the walk makes is a call the system
makes at a position it reaches (`Made`): some position as the walk makes them
(`Proper`) has an item whose call, rule, needs, catch-all and priority are the
node's. Its promises, denies and the rest of what `graph.json` and `bids.json`
write of it are its rule's, and its `when` is written from its needs.

- `walkWith_nodes`: every node of the walk from the root, its expansions from
  any `f` meeting `FetchOk`.
- `walkWith_offered`: so every node is an offer `Spec.offers` makes at a
  position the walk reaches (`item_offered`, `mem_items`).
- `item_of_expansion`: and the other way, an offer or catch-all whose call
  some hand the seat can be dealt shows is an item (`item_of`).
- `walkWith_children`: each node's children are made at the position after
  its call there (`Placed`, kept by every step of the walk).
-/

namespace Bid.Build

variable (f : Pos → Id Expansion) (sys : System)

theorem mem_forIn_push {α β : Type} (l : List α) (acc : Array β) (skip : α → Bool) (g : α → β) (b : β)
    (h : b ∈ Id.run (forIn l acc fun x s => if skip x = true then pure (ForInStep.yield s)
      else pure (ForInStep.yield (s.push (g x))))) : b ∈ acc ∨ ∃ x ∈ l, skip x = false ∧ b = g x := by
  induction l generalizing acc with
  | nil => exact .inl (by simpa using h)
  | cons x l ih =>
    simp only [List.forIn_cons] at h
    by_cases hs : skip x = true
    · simp only [hs, ↓reduceIte] at h
      rcases ih _ h with h | ⟨y, hy, hk, rfl⟩
      · exact .inl h
      · exact .inr ⟨y, List.mem_cons_of_mem _ hy, hk, rfl⟩
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
      rcases ih _ h with h | ⟨y, hy, hk, rfl⟩
      · rcases Array.mem_push.mp h with h | rfl
        · exact .inl h
        · exact .inr ⟨x, List.mem_cons_self .., by simpa using hs, rfl⟩
      · exact .inr ⟨y, List.mem_cons_of_mem _ hy, hk, rfl⟩

theorem mem_items {dealable : Nat} {ts : List Situation} {o : Offers} {n : Option (Array System.Notice)}
    {it : Item} (h : it ∈ (expansionOf dealable ts o n).items) :
    ((it.offer ∈ o.offers ∧ it.catchAll = false) ∨ (o.catchAll = some it.offer ∧ it.catchAll = true)) ∧
      it.shown = System.shownBy o dealable it.offer.call ∧
      (System.shownBy o dealable it.offer.call &&& dealable == 0) = false := by
  unfold expansionOf at h
  have := mem_forIn_push _ #[] _ _ it h
  rcases this with h | ⟨⟨x, b⟩, hx, hk, rfl⟩
  · simp at h
  · simp only [List.mem_append, List.mem_map, Prod.mk.injEq, Option.mem_toList] at hx
    rcases hx with ⟨y, hy, rfl, rfl⟩ | ⟨y, hy, rfl, rfl⟩
    · exact ⟨.inl ⟨hy, rfl⟩, rfl, hk⟩
    · exact ⟨.inr ⟨hy, rfl⟩, rfl, hk⟩

theorem mem_forIn_push_of {α β : Type} (l : List α) (acc : Array β) (skip : α → Bool) (g : α → β) {b : β}
    (h : b ∈ acc ∨ ∃ x ∈ l, skip x = false ∧ b = g x) :
    b ∈ Id.run (forIn l acc fun x s => if skip x = true then pure (ForInStep.yield s)
      else pure (ForInStep.yield (s.push (g x)))) := by
  induction l generalizing acc with
  | nil =>
    rcases h with h | ⟨x, hx, -⟩
    · simpa using h
    · cases hx
  | cons x l ih =>
    simp only [List.forIn_cons]
    by_cases hs : skip x = true
    · simp only [hs, ↓reduceIte]
      apply ih
      rcases h with h | ⟨y, hy, hk, rfl⟩
      · exact .inl h
      · rcases List.mem_cons.mp hy with rfl | hy
        · rw [hs] at hk; cases hk
        · exact .inr ⟨y, hy, hk, rfl⟩
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      apply ih
      rcases h with h | ⟨y, hy, hk, rfl⟩
      · exact .inl (Array.mem_push_of_mem _ h)
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact .inl Array.mem_push_self
        · exact .inr ⟨y, hy, hk, rfl⟩

/-- An offer, or the catch-all, whose call some hand the seat can be dealt
shows is an item. -/
theorem item_of {dealable : Nat} {ts : List Situation} {o : Offers} {n : Option (Array System.Notice)} {x : Offer}
    (hx : x ∈ o.offers ∨ o.catchAll = some x) (hs : (System.shownBy o dealable x.call &&& dealable == 0) = false) :
    ∃ it ∈ (expansionOf dealable ts o n).items, it.offer = x := by
  unfold expansionOf
  rcases hx with hx | hx
  · exact ⟨_, mem_forIn_push_of _ #[] _ _ (.inr ⟨(x, false), by simp [hx], hs, rfl⟩), rfl⟩
  · exact ⟨_, mem_forIn_push_of _ #[] _ _ (.inr ⟨(x, true), by simp [hx], hs, rfl⟩), rfl⟩

/-- `item_of`, at a position: an offer there, or its catch-all, whose call some
hand the seat can be dealt shows is an item. -/
theorem item_of_expansion {s : State} {ts : List Situation} {x : Offer}
    (hx : x ∈ (expansion s ts).offers.offers ∨ (expansion s ts).offers.catchAll = some x)
    (hs : (System.shownBy (expansion s ts).offers s.dealable x.call &&& s.dealable == 0) = false) :
    ∃ it ∈ (expansion s ts).items, it.offer = x := by
  unfold expansion at hx hs ⊢
  generalize System.offersNoting s ts s.dealable (Thunk.mk fun _ => s.partnerBounds) = pr at hx hs ⊢
  obtain ⟨o, n⟩ := pr
  exact item_of hx hs

/-- Node `n` is a call the system makes at a position the walk can make. -/
def Made (n : Node) : Prop :=
  ∃ r, Proper sys r ∧ ∃ it ∈ (expansion r.state r.tiers).items,
    n.call = it.offer.call ∧ n.rule = it.offer.rule ∧ n.needs = it.offer.needs ∧ n.catchAll = it.catchAll ∧
      n.priority = it.priority

/-- Every node of `st` is made. -/
def NodesOk (st : Walk) : Prop := ∀ n ∈ st.graph.nodes, Made sys n

theorem NodesOk.of_nodes {st st' : Walk} (h : st'.graph.nodes = st.graph.nodes) (hs : NodesOk sys st) :
    NodesOk sys st' := fun n hn => hs n (h ▸ hn)

theorem report_nodes (st : Walk) (d : Diagnostic) : (st.report d).graph.nodes = st.graph.nodes := by
  unfold Walk.report; dsimp only; split <;> rfl

theorem foldl_report_nodes {α : Type} (l : List α) (g : α → Diagnostic) (st : Walk) :
    (l.foldl (fun st t => st.report (g t)) st).graph.nodes = st.graph.nodes := by
  induction l generalizing st with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih, report_nodes]

theorem note_nodes (st : Walk) (c : Checked) (path : String) : (st.note c path).graph.nodes = st.graph.nodes := by
  unfold Walk.note
  have := foldl_report_nodes c.diagnostics.toList (fun d => { d with path }) st
  rw [Array.foldl_toList] at this
  exact this

theorem gap_nodes (st : Walk) (p : Pos) (path : String) (dealt : Unit → Bool) :
    (st.gap p path dealt).graph.nodes = st.graph.nodes := by
  unfold Walk.gap; split
  · rfl
  · dsimp only; split <;> rfl

theorem revisit_nodes (st : Walk) (p : Pos) (path : String) (ids : Array Nat) :
    (st.revisit p path ids).graph.nodes = st.graph.nodes := by
  unfold Walk.revisit; dsimp only; split
  · rw [gap_nodes]
  · rfl

theorem finish_nodes (st : Walk) (p : Pos) (path : String) (ids : Array Nat) (dealt : Bool) :
    (st.finish p path ids dealt).graph.nodes = st.graph.nodes := by
  unfold Walk.finish; dsimp only; split
  · rw [gap_nodes]
  · rfl

theorem cap_nodes (st : Walk) (after : String) : (st.cap after).graph.nodes = st.graph.nodes := rfl

/-- A node with its children set is made as it was. -/
theorem made_children {n : Node} (h : Made sys n) (c : Array Nat) : Made sys { n with children := c } := h

theorem setChildren_nodesOk {st : Walk} (hs : NodesOk sys st) (i : Nat) (c : Array Nat) :
    NodesOk sys (st.setChildren i c) := by
  intro n hn
  unfold Walk.setChildren at hn
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hn
  rw [Array.getElem_modify]
  have hj' : j < st.graph.nodes.size := by simpa using hj
  split
  · exact made_children sys (hs _ (Array.getElem_mem hj')) c
  · exact hs _ (Array.getElem_mem hj')

theorem addNode_nodesOk {st : Walk} (hs : NodesOk sys st) (k : Key) {node : Node} (hm : Made sys node) :
    NodesOk sys (st.addNode k node).2 := by
  intro n hn
  unfold Walk.addNode at hn
  split at hn
  · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hn
    simp only [Array.set!_eq_setIfInBounds] at hj ⊢
    have hj' : j < st.graph.nodes.size := by simpa using hj
    rename_i i _
    by_cases h : i = j
    · subst h; simp only [Array.getElem_setIfInBounds_self]; exact hm
    · rw [Array.getElem_setIfInBounds_ne hj' h]; exact hs _ (Array.getElem_mem hj')
  · rcases Array.mem_push.mp hn with hn | rfl
    · exact hs n hn
    · exact hm

/-- What `nodesFrom` keeps, given that `walkFrom` one call deeper keeps it. -/
theorem nodes_nodesOk {fuel : Nat}
    (hw : ∀ p path st, Proper sys p → NodesOk sys st → NodesOk sys ((walkFrom f fuel p path).run st).2)
    {r : Pos} (hr : Proper sys r) (k : Key) (path : String) :
    ∀ (calls : List (Item × Next × List Diagnostic)) (ids : Array Nat) (st : Walk),
    (∀ c ∈ calls, c ∈ (expandAt sys (Dispatch.of sys.situations) r).calls) → NodesOk sys st →
    NodesOk sys ((nodesFrom f fuel k path calls ids).run st).2 := by
  intro calls
  induction calls with
  | nil => intro ids st _ hs; rw [nodesFrom_nil]; exact hs
  | cons c rest ih =>
    intro ids st hsub hs
    obtain ⟨it, nx, tie⟩ := c
    have hc := hsub _ (List.mem_cons_self ..)
    rw [calls_expandAt] at hc
    obtain ⟨it', hit, hc⟩ := List.mem_map.mp hc
    replace hit := Array.mem_toList_iff.mp hit
    simp only [Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl, rfl⟩ := hc
    rw [nodesFrom_cons]
    dsimp only
    have hm : Made sys (Node.mk it'.offer.call it'.offer.rule it'.offer.needs it'.catchAll it'.priority
        (k.side == .northSouth) #[]) := ⟨r, hr, it', hit, rfl, rfl, rfl, rfl, rfl⟩
    have h1 := addNode_nodesOk sys hs k hm
    generalize st.addNode k _ = a at h1 ⊢
    obtain ⟨i, st1⟩ := a
    dsimp only at h1 ⊢
    have h2 := h1.of_nodes sys (foldl_report_nodes (tieAt (Dispatch.of sys.situations)
      ((expansion r.state r.tiers).next r.state it')) (fun t => { t with path := extend path it'.offer.call }) st1)
    generalize (tieAt (Dispatch.of sys.situations) ((expansion r.state r.tiers).next r.state it')).foldl _ st1 = st2
      at h2 ⊢
    have h3 : ∃ children st3, stepTo f fuel (Next.ofPure sys (Dispatch.of sys.situations)
        ((expansion r.state r.tiers).next r.state it')) (extend path it'.offer.call) st2 = (children, st3) ∧
        NodesOk sys st3 := by
      generalize hx : Next.ofPure sys (Dispatch.of sys.situations) ((expansion r.state r.tiers).next r.state it') = x
      cases x with
      | pos q => exact ⟨_, _, rfl, hw q _ st2 (proper_ofPure sys hr hit hx).1 h2⟩
      | capped => exact ⟨_, _, rfl, h2.of_nodes sys (cap_nodes _ _)⟩
      | ends => exact ⟨_, _, rfl, h2⟩
    obtain ⟨children, st3, he, h3⟩ := h3
    rw [he]
    exact ih (ids.push i) _ (fun c hc => hsub c (List.mem_cons_of_mem _ hc)) (setChildren_nodesOk sys h3 i children)

theorem walk_nodesOk (hf : FetchOk f sys) :
    ∀ fuel p path st, Proper sys p → NodesOk sys st → NodesOk sys ((walkFrom f fuel p path).run st).2 := by
  intro fuel
  induction fuel with
  | zero => intro p path st _ hs; rw [walkFrom_zero]; exact hs
  | succ fuel ih =>
    intro p path st hp hs
    rw [walkFrom_run]
    rcases st.done[p.slot]? with _ | ids
    · obtain ⟨r, hr, -, hfr⟩ := hf p hp
      simp only [hfr]
      have h1 : NodesOk sys (({ st with done := st.done.insert p.slot #[] } : Walk).note
          (expandAt sys (Dispatch.of sys.situations) r).checked path) :=
        NodesOk.of_nodes sys (note_nodes _ _ _) hs
      have h2 := nodes_nodesOk f sys ih hr p.slot.1 path _ #[] _ (fun _ h => h) h1
      generalize (nodesFrom f fuel p.slot.1 path _ #[]).run _ = res at h2 ⊢
      exact h2.of_nodes sys (finish_nodes _ _ _ _ _)
    · exact hs.of_nodes sys (revisit_nodes _ _ _ _)

/-- Every node of the walk from the root is a call the system makes at a
position it reaches. -/
theorem walkWith_nodes (hf : FetchOk f sys) : ∀ n ∈ (walkWith f sys).graph.nodes, Made sys n := by
  obtain ⟨r0, hr0, -, hf0⟩ := hf (rootPos sys) (proper_root sys)
  have hroot : walkWith f sys = ((nodesFrom f (sys.maxDepth + 1) (rootPos sys).slot.1 ""
      (Id.run (f (rootPos sys))).calls #[]).run (({} : Walk).note (Id.run (f (rootPos sys))).checked "")).2 := rfl
  rw [hroot, hf0]
  have h0 : NodesOk sys (({} : Walk).note (expandAt sys (Dispatch.of sys.situations) r0).checked "") :=
    NodesOk.of_nodes sys (note_nodes _ _ _) fun n hn => by simp at hn
  exact nodes_nodesOk f sys (walk_nodesOk f sys hf (sys.maxDepth + 1)) hr0 _ "" _ #[] _ (fun _ h => h) h0

/-- An item of the expansion at a position as the walk makes them is an offer
`Spec.offers` makes there, the catch-all among them. -/
theorem item_offered {r : Pos} (hr : Proper sys r) {it : Item} (hit : it ∈ (expansion r.state r.tiers).items) :
    (it.offer ∈ (Spec.offers sys r.state).offers ∧ it.catchAll = false) ∨
      ((Spec.offers sys r.state).catchAll = some it.offer ∧ it.catchAll = true) := by
  unfold expansion at hit
  have h := (mem_items (o := (System.offersNoting r.state r.tiers r.state.dealable
    (Thunk.mk fun _ => r.state.partnerBounds)).1) (n := some (System.offersNoting r.state r.tiers r.state.dealable
    (Thunk.mk fun _ => r.state.partnerBounds)).2) hit).1
  have ho : (System.offersNoting r.state r.tiers r.state.dealable (Thunk.mk fun _ => r.state.partnerBounds)).1 =
      Spec.offers sys r.state := by
    rw [hr.2.1]; exact Spec.offersAt_eq sys r.state
  rw [ho] at h
  exact h

/-- Every node of the walk from the root is an offer `Spec.offers` makes at a
position the walk reaches: its call, rule and needs, the catch-all where the
node is. -/
theorem walkWith_offered (hf : FetchOk f sys) (n : Node) (hn : n ∈ (walkWith f sys).graph.nodes) :
    ∃ r, Proper sys r ∧ ∃ x : Offer, n.call = x.call ∧ n.rule = x.rule ∧ n.needs = x.needs ∧
      ((x ∈ (Spec.offers sys r.state).offers ∧ n.catchAll = false) ∨
        ((Spec.offers sys r.state).catchAll = some x ∧ n.catchAll = true)) := by
  obtain ⟨r, hr, it, hit, hc, hru, hne, hca, -⟩ := walkWith_nodes f sys hf n hn
  refine ⟨r, hr, it.offer, hc, hru, hne, ?_⟩
  rw [hca]
  exact item_offered sys hr hit

/-! ## Each node at its position -/

/-- Two positions as the walk makes them with one key are in one slot. -/
theorem slot_of_key (hn : sys.noNames = true) {r r' : Pos} (hr : Proper sys r) (hr' : Proper sys r')
    (hk : r.slot.1 = r'.slot.1) : r.slot = r'.slot := by
  have hk' : key r.state = key r'.state := by rw [hr.2.2, hr'.2.2] at hk; exact hk
  obtain ⟨ht, -, -⟩ := share hn hr.1 hr'.1 hk'
  rw [hr.2.2, hr'.2.2, hr.2.1, hr'.2.1, hk', ht]

theorem shown_of_mem {s : State} {ts : List Situation} {it : Item} (h : it ∈ (expansion s ts).items) :
    it.shown = System.shownBy (expansion s ts).offers s.dealable it.offer.call := by
  unfold expansion at h ⊢
  generalize System.offersNoting s ts s.dealable (Thunk.mk fun _ => s.partnerBounds) = pr at h ⊢
  obtain ⟨o, n⟩ := pr
  exact (mem_items h).2.1

/-- Calls alike at two positions with one key lead to positions with one key. -/
theorem next_key (hn : sys.noNames = true) {r r' : Pos} (hr : Proper sys r) (hr' : Proper sys r')
    (hk : r.slot.1 = r'.slot.1) {it it' : Item} (hit : it ∈ (expansion r.state r.tiers).items)
    (hit' : it' ∈ (expansion r'.state r'.tiers).items) (hc : it.offer.call = it'.offer.call) :
    key ((expansion r.state r.tiers).next r.state it) = key ((expansion r'.state r'.tiers).next r'.state it') := by
  have hs := slot_of_key sys hn hr hr' hk
  have hE : expansion r'.state r'.tiers = expansion r.state r.tiers := expansion_of_slot sys hn hr hr' hs.symm
  rw [hE] at hit' ⊢
  have hsh : it'.shown = it.shown := by
    rw [shown_of_mem hit, shown_of_mem hit', hc]
  have hnext : (expansion r.state r.tiers).next r'.state it' = (expansion r.state r.tiers).next r'.state it := by
    unfold Expansion.next; rw [hsh, hc]
  rw [hnext]
  have hkk : key r.state = key r'.state := by have := hk; rw [hr.2.2, hr'.2.2] at this; exact this
  obtain ⟨-, -, h3⟩ := share hn hr.1 hr'.1 hkk
  rw [hr.2.1] at hit ⊢
  exact (h3 it hit).2.2

theorem state_ofPure {d : Dispatch} {e : State} {q : Pos} (h : Next.ofPure sys d e = .pos q) : q.state = e := by
  unfold Next.ofPure at h
  split at h
  · cases h
  · split at h
    · cases h
    · simp only [Next.pos.injEq] at h; subst h; rfl

/-- Node `n` has item `it`'s call, rule, needs, catch-all and priority. -/
def Fields (n : Node) (it : Item) : Prop :=
  n.call = it.offer.call ∧ n.rule = it.offer.rule ∧ n.needs = it.offer.needs ∧ n.catchAll = it.catchAll ∧
    n.priority = it.priority

/-- Node `n` is made at a position as the walk makes them whose key is `k`. -/
def MadeAt (k : Key) (n : Node) : Prop :=
  ∃ r, Proper sys r ∧ r.slot.1 = k ∧ ∃ it ∈ (expansion r.state r.tiers).items, Fields n it

/-- Node `j` of `st` is filed under key `k`. -/
def At (st : Walk) (k : Key) (j : Nat) : Prop := ∃ c : Call, st.nodeAt[(k, c)]? = some j

/-- `st'` files every node where `st` does. -/
def Files (st st' : Walk) : Prop := ∀ (a : Key × Call) (j : Nat), st.nodeAt[a]? = some j → st'.nodeAt[a]? = some j

theorem Files.refl (st : Walk) : Files st st := fun _ _ h => h
theorem Files.trans {a b c : Walk} (h1 : Files a b) (h2 : Files b c) : Files a c := fun x j h => h2 x j (h1 x j h)
theorem At.files {st st' : Walk} {k : Key} {j : Nat} (h : At st k j) (hf : Files st st') : At st' k j :=
  let ⟨c, hc⟩ := h; ⟨c, hf _ _ hc⟩

/-- What the walk keeps of its nodes: each key and call filed once, each node
filed under a key it is made at with its call, each slot's nodes filed under
its key, and each node's children filed under the key after its call. -/
structure Placed (st : Walk) : Prop where
  inj : ∀ (a b : Key × Call) (i : Nat), st.nodeAt[a]? = some i → st.nodeAt[b]? = some i → a = b
  filed : ∀ (k : Key) (c : Call) (i : Nat), st.nodeAt[(k, c)]? = some i →
    ∃ h : i < st.graph.nodes.size, st.graph.nodes[i].call = c ∧ MadeAt sys k st.graph.nodes[i]
  done : ∀ (x : Slot) (ids : Array Nat), st.done[x]? = some ids → ∀ j ∈ ids, At st x.1 j
  children : ∀ (i : Nat) (h : i < st.graph.nodes.size), ∃ r, Proper sys r ∧ ∃ it ∈ (expansion r.state r.tiers).items,
    Fields st.graph.nodes[i] it ∧
      ∀ j ∈ st.graph.nodes[i].children, At st (key ((expansion r.state r.tiers).next r.state it)) j

/-- `st'` has the nodes, filing and slots of `st`. -/
def Quiet (st st' : Walk) : Prop :=
  st'.graph.nodes = st.graph.nodes ∧ st'.nodeAt = st.nodeAt ∧ st'.done = st.done

theorem Quiet.trans {a b c : Walk} (h1 : Quiet a b) (h2 : Quiet b c) : Quiet a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem Placed.quiet {st st' : Walk} (h : Placed sys st) (q : Quiet st st') : Placed sys st' := by
  obtain ⟨hn, ha, hd⟩ := q
  have hA : ∀ k j, At st' k j ↔ At st k j := by intro k j; unfold At; rw [ha]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ha]; exact h.inj
  · simp only [ha, hn]; exact h.filed
  · intro x ids hx j hj; rw [hA]; rw [hd] at hx; exact h.done x ids hx j hj
  · simp only [hn, hA]; exact h.children

theorem report_quiet (st : Walk) (d : Diagnostic) : Quiet st (st.report d) := by
  unfold Walk.report; dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩

theorem foldl_report_quiet {α : Type} (l : List α) (g : α → Diagnostic) (st : Walk) :
    Quiet st (l.foldl (fun st t => st.report (g t)) st) := by
  induction l generalizing st with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons a l ih => exact (report_quiet st (g a)).trans (ih _)

theorem note_quiet (st : Walk) (c : Checked) (path : String) : Quiet st (st.note c path) := by
  unfold Walk.note
  have := foldl_report_quiet c.diagnostics.toList (fun d => { d with path }) st
  rw [Array.foldl_toList] at this
  exact this

theorem gap_quiet (st : Walk) (p : Pos) (path : String) (dealt : Unit → Bool) : Quiet st (st.gap p path dealt) := by
  unfold Walk.gap; split
  · exact ⟨rfl, rfl, rfl⟩
  · dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩

theorem revisit_quiet (st : Walk) (p : Pos) (path : String) (ids : Array Nat) : Quiet st (st.revisit p path ids) := by
  unfold Walk.revisit; dsimp only; split
  · refine Quiet.trans ?_ (gap_quiet _ _ _ _); exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem finish_quiet (st : Walk) (p : Pos) (path : String) (ids : Array Nat) (dealt : Bool) :
    Quiet ({ st with done := st.done.insert p.slot ids } : Walk) (st.finish p path ids dealt) := by
  unfold Walk.finish; dsimp only; split
  · exact gap_quiet _ _ _ _
  · exact ⟨rfl, rfl, rfl⟩

theorem cap_quiet (st : Walk) (after : String) : Quiet st (st.cap after) := ⟨rfl, rfl, rfl⟩

theorem addNode_placed {st : Walk} (h : Placed sys st) (k : Key) {node : Node}
    (hm : ∃ r, Proper sys r ∧ r.slot.1 = k ∧ ∃ it ∈ (expansion r.state r.tiers).items, Fields node it)
    (hc : node.children = #[]) :
    Placed sys (st.addNode k node).2 ∧ (st.addNode k node).2.nodeAt[(k, node.call)]? = some (st.addNode k node).1 ∧
      Files st (st.addNode k node).2 := by
  have hm' : MadeAt sys k node := hm
  unfold Walk.addNode
  split
  · rename_i i hi
    refine ⟨⟨h.inj, ?_, h.done, ?_⟩, hi, Files.refl _⟩
    · intro k' c' i' hi'
      obtain ⟨hlt', hcall, hmade⟩ := h.filed _ _ _ hi'
      simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
      refine ⟨hlt', ?_⟩
      by_cases he : i = i'
      · subst he
        have := h.inj _ _ _ hi hi'
        simp only [Prod.mk.injEq] at this
        obtain ⟨rfl, rfl⟩ := this
        simp only [Array.getElem_setIfInBounds_self, true_and]
        exact hm'
      · rw [Array.getElem_setIfInBounds_ne hlt' he]; exact ⟨hcall, hmade⟩
    · intro j hj
      simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds] at hj ⊢
      by_cases he : i = j
      · subst he
        simp only [Array.getElem_setIfInBounds_self]
        obtain ⟨r, hr, -, it, hit, hf⟩ := hm
        exact ⟨r, hr, it, hit, hf, fun j hj => by rw [hc] at hj; simp at hj⟩
      · rw [Array.getElem_setIfInBounds_ne hj he]; exact h.children j hj
  · rename_i hnone
    dsimp only
    have hF : Files st { st with graph.nodes := st.graph.nodes.push node, nodeAt := st.nodeAt.insert (k, node.call) st.graph.nodes.size } := by
      intro a j ha
      simp only [Std.HashMap.getElem?_insert, beq_iff_eq]
      split
      · rename_i he; subst he; rw [hnone] at ha; cases ha
      · exact ha
    refine ⟨⟨?_, ?_, fun x ids hx j hj => (h.done x ids hx j hj).files hF, ?_⟩, by simp, hF⟩
    · intro a b i' ha hb
      simp only [Std.HashMap.getElem?_insert, beq_iff_eq] at ha hb
      split at ha <;> split at hb
      · rename_i h1 h2; exact h1.symm.trans h2
      · cases ha; obtain ⟨hlt, -⟩ := h.filed _ _ _ hb; omega
      · cases hb; obtain ⟨hlt, -⟩ := h.filed _ _ _ ha; omega
      · exact h.inj _ _ _ ha hb
    · intro k' c' i' hi'
      simp only [Std.HashMap.getElem?_insert, beq_iff_eq] at hi'
      split at hi'
      · rename_i he
        cases hi'
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        refine ⟨by simp, ?_⟩
        simp only [Array.getElem_push_eq, true_and]
        exact hm'
      · obtain ⟨hlt, hcall, hmade⟩ := h.filed _ _ _ hi'
        refine ⟨by simp; omega, ?_⟩
        rw [Array.getElem_push_lt hlt]; exact ⟨hcall, hmade⟩
    · intro j hj
      simp only [Array.size_push] at hj
      by_cases hlt : j < st.graph.nodes.size
      · rw [Array.getElem_push_lt hlt]
        obtain ⟨r, hr, it, hit, hf, hch⟩ := h.children j hlt
        exact ⟨r, hr, it, hit, hf, fun j' hj' => (hch j' hj').files hF⟩
      · have : j = st.graph.nodes.size := by omega
        subst this
        simp only [Array.getElem_push_eq]
        obtain ⟨r, hr, -, it, hit, hf⟩ := hm
        exact ⟨r, hr, it, hit, hf, fun j hj => by rw [hc] at hj; simp at hj⟩

theorem setChildren_placed {st : Walk} (h : Placed sys st) {k : Key} {c : Call} {i : Nat}
    (hi : st.nodeAt[(k, c)]? = some i) (ch : Array Nat)
    (hch : ∀ r, Proper sys r → r.slot.1 = k → ∀ it ∈ (expansion r.state r.tiers).items, it.offer.call = c →
      ∀ j ∈ ch, At st (key ((expansion r.state r.tiers).next r.state it)) j) :
    Placed sys (st.setChildren i ch) := by
  obtain ⟨hlt, hcall, r, hr, hk, it, hit, hf⟩ := h.filed _ _ _ hi
  unfold Walk.setChildren
  refine ⟨h.inj, ?_, h.done, ?_⟩
  · intro k' c' i' hi'
    obtain ⟨hlt', hc', hm'⟩ := h.filed _ _ _ hi'
    refine ⟨by simpa using hlt', ?_⟩
    rw [Array.getElem_modify]
    split
    · exact ⟨hc', hm'⟩
    · exact ⟨hc', hm'⟩
  · intro j hj
    have hj' : j < st.graph.nodes.size := by simpa using hj
    rw [Array.getElem_modify]
    split
    · rename_i he; subst he
      exact ⟨r, hr, it, hit, hf, fun j' hj' => hch r hr hk it hit (hf.1.symm.trans hcall) j' hj'⟩
    · exact h.children j hj'

/-- What `walkFrom f fuel` keeps of the nodes, and that the nodes it gives
back are filed under its position's key. -/
def WalkPlaced (fuel : Nat) : Prop :=
  ∀ p path st, Proper sys p → Placed sys st →
    Placed sys ((walkFrom f fuel p path).run st).2 ∧ Files st ((walkFrom f fuel p path).run st).2 ∧
      ∀ j ∈ ((walkFrom f fuel p path).run st).1, At ((walkFrom f fuel p path).run st).2 p.slot.1 j

theorem nodes_placed (hn : sys.noNames = true) {fuel : Nat} (hw : WalkPlaced f sys fuel) {r : Pos}
    (hr : Proper sys r) (k : Key) (hk : r.slot.1 = k) (path : String) :
    ∀ (calls : List (Item × Next × List Diagnostic)) (ids : Array Nat) (st : Walk),
    (∀ c ∈ calls, c ∈ (expandAt sys (Dispatch.of sys.situations) r).calls) → Placed sys st →
    (∀ j ∈ ids, At st k j) →
    Placed sys ((nodesFrom f fuel k path calls ids).run st).2 ∧ Files st ((nodesFrom f fuel k path calls ids).run st).2 ∧
      ∀ j ∈ ((nodesFrom f fuel k path calls ids).run st).1, At ((nodesFrom f fuel k path calls ids).run st).2 k j := by
  intro calls
  induction calls with
  | nil => intro ids st _ hs hids; rw [nodesFrom_nil]; exact ⟨hs, Files.refl _, hids⟩
  | cons c rest ih =>
    intro ids st hsub hs hids
    obtain ⟨it, nx, tie⟩ := c
    have hc := hsub _ (List.mem_cons_self ..)
    rw [calls_expandAt] at hc
    obtain ⟨it', hit, hc⟩ := List.mem_map.mp hc
    replace hit := Array.mem_toList_iff.mp hit
    simp only [Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl, rfl⟩ := hc
    rw [nodesFrom_cons]
    dsimp only
    have hm : ∃ r', Proper sys r' ∧ r'.slot.1 = k ∧ ∃ x ∈ (expansion r'.state r'.tiers).items,
        Fields (Node.mk it'.offer.call it'.offer.rule it'.offer.needs it'.catchAll it'.priority
          (k.side == .northSouth) #[]) x :=
      ⟨r, hr, hk, it', hit, rfl, rfl, rfl, rfl, rfl⟩
    have hc0 : (Node.mk it'.offer.call it'.offer.rule it'.offer.needs it'.catchAll it'.priority
        (k.side == .northSouth) #[]).children = #[] := rfl
    have hcall0 : (Node.mk it'.offer.call it'.offer.rule it'.offer.needs it'.catchAll it'.priority
        (k.side == .northSouth) #[]).call = it'.offer.call := rfl
    generalize (Node.mk it'.offer.call it'.offer.rule it'.offer.needs it'.catchAll it'.priority
      (k.side == .northSouth) #[]) = node at hm hc0 hcall0 ⊢
    obtain ⟨h1, hat1, hf1⟩ := addNode_placed sys hs k hm hc0
    rw [hcall0] at hat1
    generalize st.addNode k node = a at h1 hat1 hf1 ⊢
    obtain ⟨i, st1⟩ := a
    dsimp only at h1 hat1 hf1 ⊢
    have q2 := foldl_report_quiet (tieAt (Dispatch.of sys.situations)
      ((expansion r.state r.tiers).next r.state it')) (fun t => { t with path := extend path it'.offer.call }) st1
    have h2 := h1.quiet sys q2
    generalize (tieAt (Dispatch.of sys.situations) ((expansion r.state r.tiers).next r.state it')).foldl _ st1 = st2
      at q2 h2 ⊢
    have hf2 : Files st1 st2 := fun a j h => by rw [q2.2.1]; exact h
    have h3 : ∃ children st3, stepTo f fuel (Next.ofPure sys (Dispatch.of sys.situations)
        ((expansion r.state r.tiers).next r.state it')) (extend path it'.offer.call) st2 = (children, st3) ∧
        Placed sys st3 ∧ Files st2 st3 ∧
        ∀ j ∈ children, At st3 (key ((expansion r.state r.tiers).next r.state it')) j := by
      generalize hx : Next.ofPure sys (Dispatch.of sys.situations) ((expansion r.state r.tiers).next r.state it') = x
      cases x with
      | pos q =>
        have hq := (proper_ofPure sys hr hit hx).1
        obtain ⟨p3, f3, c3⟩ := hw q (extend path it'.offer.call) st2 hq h2
        have hkq : q.slot.1 = key ((expansion r.state r.tiers).next r.state it') := by
          rw [hq.2.2, state_ofPure sys hx]
        exact ⟨_, _, rfl, p3, f3, fun j hj => by rw [← hkq]; exact c3 j hj⟩
      | capped => exact ⟨_, _, rfl, h2.quiet sys (cap_quiet _ _), fun _ _ h => h, fun _ hj => by simp at hj⟩
      | ends => exact ⟨_, _, rfl, h2, Files.refl _, fun _ hj => by simp at hj⟩
    obtain ⟨children, st3, he, h3, hf3, hc3⟩ := h3
    rw [he]
    dsimp only
    have hat3 := hf3 _ _ (hf2 _ _ hat1)
    have h4 : Placed sys (st3.setChildren i children) := setChildren_placed sys h3 hat3 children
      (fun r'' hr'' hk'' it'' hit'' hc'' j hj => by
        rw [next_key sys hn hr'' hr (hk''.trans hk.symm) hit'' hit hc'']; exact hc3 j hj)
    have hF : Files st (st3.setChildren i children) := hf1.trans (hf2.trans hf3)
    obtain ⟨p5, f5, c5⟩ := ih (ids.push i) (st3.setChildren i children)
      (fun c hc => hsub c (List.mem_cons_of_mem _ hc)) h4 (fun j hj => by
        rcases Array.mem_push.mp hj with hj | rfl
        · exact (hids j hj).files hF
        · exact ⟨_, hat3⟩)
    exact ⟨p5, hF.trans f5, c5⟩

theorem walk_placed (hn : sys.noNames = true) (hf : FetchOk f sys) : ∀ fuel, WalkPlaced f sys fuel := by
  intro fuel
  induction fuel with
  | zero => intro p path st _ hs; rw [walkFrom_zero]; exact ⟨hs, Files.refl _, fun _ h => by simp at h⟩
  | succ fuel ih =>
    intro p path st hp hs
    rw [walkFrom_run]
    rcases hlook : st.done[p.slot]? with _ | ids
    · obtain ⟨r, hr, hrs, hfr⟩ := hf p hp
      simp only [hfr]
      have h0 : Placed sys ({ st with done := st.done.insert p.slot #[] } : Walk) := by
        refine ⟨hs.inj, hs.filed, ?_, hs.children⟩
        intro x ids hx j hj
        simp only [Std.HashMap.getElem?_insert, beq_iff_eq] at hx
        split at hx
        · cases hx; simp at hj
        · exact hs.done x ids hx j hj
      have q1 := note_quiet ({ st with done := st.done.insert p.slot #[] } : Walk)
        (expandAt sys (Dispatch.of sys.situations) r).checked path
      have h1 := h0.quiet sys q1
      obtain ⟨p2, f2, c2⟩ := nodes_placed f sys hn ih hr p.slot.1 (by rw [hrs]) path _ #[] _ (fun _ h => h) h1
        (fun _ h => by simp at h)
      generalize (nodesFrom f fuel p.slot.1 path _ #[]).run _ = res at p2 f2 c2 ⊢
      obtain ⟨ids, st2⟩ := res
      dsimp only at p2 f2 c2 ⊢
      have h3 : Placed sys ({ st2 with done := st2.done.insert p.slot ids } : Walk) := by
        refine ⟨p2.inj, p2.filed, ?_, p2.children⟩
        intro x ids' hx j hj
        simp only [Std.HashMap.getElem?_insert, beq_iff_eq] at hx
        split at hx
        · rename_i he; cases hx; rw [← he]; exact c2 j hj
        · exact p2.done x ids' hx j hj
      have q4 := finish_quiet st2 p path ids (expandAt sys (Dispatch.of sys.situations) r).dealt
      refine ⟨h3.quiet sys q4, fun a j h => ?_, fun j hj => ?_⟩
      · rw [q4.2.1]; exact f2 a j (by rw [q1.2.1]; exact h)
      · obtain ⟨c, hc⟩ := c2 j hj
        exact ⟨c, by rw [q4.2.1]; exact hc⟩
    · dsimp only
      have q := revisit_quiet st p path ids
      refine ⟨hs.quiet sys q, fun a j h => by rw [q.2.1]; exact h, fun j hj => ?_⟩
      obtain ⟨c, hc⟩ := hs.done _ _ hlook j hj
      exact ⟨c, by rw [q.2.1]; exact hc⟩

theorem walkWith_placed (hn : sys.noNames = true) (hf : FetchOk f sys) : Placed sys (walkWith f sys) := by
  obtain ⟨r0, hr0, hrs0, hf0⟩ := hf (rootPos sys) (proper_root sys)
  have hroot : walkWith f sys = ((nodesFrom f (sys.maxDepth + 1) (rootPos sys).slot.1 ""
      (Id.run (f (rootPos sys))).calls #[]).run (({} : Walk).note (Id.run (f (rootPos sys))).checked "")).2 := rfl
  rw [hroot, hf0]
  have h0 : Placed sys ({} : Walk) :=
    ⟨fun _ _ _ h => by simp at h, fun _ _ _ h => by simp at h, fun _ _ h => by simp at h,
      fun _ h => by simp at h⟩
  have h1 := h0.quiet sys (note_quiet ({} : Walk) (expandAt sys (Dispatch.of sys.situations) r0).checked "")
  exact (nodes_placed f sys hn (walk_placed f sys hn hf (sys.maxDepth + 1)) hr0 _ (by rw [hrs0]) "" _ #[] _
    (fun _ h => h) h1 (fun _ h => by simp at h)).1

/-- Each node of the walk from the root is made at a position the walk
reaches, and each of its children is made at the position after its call
there. -/
theorem walkWith_children (hn : sys.noNames = true) (hf : FetchOk f sys) (i : Nat)
    (h : i < (walkWith f sys).graph.nodes.size) :
    ∃ r, Proper sys r ∧ ∃ it ∈ (expansion r.state r.tiers).items, Fields (walkWith f sys).graph.nodes[i] it ∧
      ∀ j ∈ (walkWith f sys).graph.nodes[i].children, ∃ hj : j < (walkWith f sys).graph.nodes.size,
        MadeAt sys (key ((expansion r.state r.tiers).next r.state it)) (walkWith f sys).graph.nodes[j] := by
  have hp := walkWith_placed f sys hn hf
  obtain ⟨r, hr, it, hit, hfl, hch⟩ := hp.children i h
  refine ⟨r, hr, it, hit, hfl, fun j hj => ?_⟩
  obtain ⟨c, hc⟩ := hch j hj
  obtain ⟨hlt, -, hm⟩ := hp.filed _ _ _ hc
  exact ⟨hlt, hm⟩

end Bid.Build
