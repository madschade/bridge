import Bid.Hands.Table
import Std.Data.HashSet.Lemmas

/-!
# Honours

In: a hand's placement. Out: its honours, all that the metrics of where
honours are (`top`, `ak`, `side-ak`) read of it: in each suit, how many of the
ace, king and queen it holds, and how many of the ace and king. A hand class
with one of its honours is a refined class.

`Placed.read` reads a metric off a hand's honours, the same as `Placed.count`
off any placement with those honours (`read_of`), so a constraint holds alike
at two placements with the same honours (`Constraint.holdsWith_of`).
`honours c` is the honours of class `c`'s placements, each once; `honoursOf i`
gives them for the class at index `i`, worked out the first time they are
asked.
-/

namespace Bid

/-- In each suit, how many of the ace, king and queen, and how many of the
ace and king. -/
structure Honours where
  top : BySuit Nat
  ak : BySuit Nat
  deriving DecidableEq, Hashable, Repr

/-- The honours of a placement. -/
def Honours.of (p : Placement) : Honours :=
  ⟨p.map (Held.count · 7), p.map (Held.count · 3)⟩

/-- A metric of where honours are, read off a hand's honours. -/
def Placed.read : Placed → Honours → Nat
  | .top s, r => r.top.get s
  | .ak s, r => r.ak.get s
  | .sideAk t, r => ((Suit.all.filter (· != t)).map r.ak.get).sum

theorem Placed.read_of (m : Placed) (p : Placement) : m.read (Honours.of p) = m.count p := by
  have : ∀ f : Suit → Nat, (BySuit.ofFn f).get = f := fun f => funext (BySuit.get_ofFn f)
  cases m <;> simp [read, count, Honours.of, BySuit.map, Function.comp_def, this]

/-- The rest of `l` added to `acc` (newest first), each element once, at its
first place; `seen` holds the elements of `acc`. -/
def onceOnto {α : Type} [BEq α] [Hashable α] (seen : Std.HashSet α) (acc : List α) : List α → List α
  | [] => acc.reverse
  | x :: xs => if seen.contains x then onceOnto seen acc xs else onceOnto (seen.insert x) (x :: acc) xs

/-- `l` with each element once, at its first place. -/
def once {α : Type} [BEq α] [Hashable α] (l : List α) : List α := onceOnto {} [] l

theorem mem_onceOnto {α : Type} [BEq α] [LawfulBEq α] [Hashable α] (l : List α) :
    ∀ (seen : Std.HashSet α) (acc : List α), (∀ z, z ∈ seen ↔ z ∈ acc) →
      ∀ y, y ∈ onceOnto seen acc l ↔ y ∈ acc ∨ y ∈ l := by
  induction l with
  | nil => intro seen acc _ y; simp [onceOnto]
  | cons x xs ih =>
    intro seen acc hs y
    unfold onceOnto
    split
    · rename_i hx
      have hx' : x ∈ acc := (hs x).mp (Std.HashSet.mem_iff_contains.mpr hx)
      rw [ih seen acc hs y, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hx'
        · exact Or.inr h
    · have hs' : ∀ z, z ∈ seen.insert x ↔ z ∈ x :: acc := by
        intro z
        rw [Std.HashSet.mem_insert, List.mem_cons, hs z, beq_iff_eq, eq_comm]
      rw [ih _ _ hs' y, List.mem_cons, List.mem_cons]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr h

theorem mem_once {α : Type} [BEq α] [LawfulBEq α] [Hashable α] {l : List α} {y : α} :
    y ∈ once l ↔ y ∈ l := by
  rw [once, mem_onceOnto l {} [] (by simp) y]; simp

/-- The honours of class `c`'s placements, each once. -/
def honours (c : HandClass) : List Honours := once ((placements c).map Honours.of)

theorem mem_honours {c : HandClass} {r : Honours} :
    r ∈ honours c ↔ ∃ p ∈ placements c, Honours.of p = r := by
  simp [honours, mem_once]

/-- Each class's honours, by its index, worked out the first time they are
asked. -/
def honoursTable : Array (Thunk (List Honours)) := HandClass.all.map fun c => Thunk.mk fun _ => honours c

/-- The honours of the class at index `i`; none past the universe. -/
def honoursOf (i : Nat) : List Honours := ((honoursTable[i]?).map Thunk.get).getD []

theorem honoursOf_eq {i : Nat} {c : HandClass} (h : HandClass.all[i]? = some c) :
    honoursOf i = honours c := by
  simp [honoursOf, honoursTable, h, thunk_get]

/-- How many values a suit's count of the ace, king and queen takes (0 to 3),
and its count of the ace and king (0 to 2). -/
def topValues : Nat := 4
def akValues : Nat := 3

/-- How many numbers `Honours.key` uses: a digit of `topValues * akValues`
for each suit. -/
def keyCount : Nat := (topValues * akValues) ^ 4

/-- A suit's two counts as one digit. -/
def suitDigit (top ak : Nat) : Nat := top % topValues * akValues + ak % akValues

/-- Honours as a number below `keyCount`; `Honours.ofKey` gives them back
where each count is in range. -/
def Honours.key (r : Honours) : Nat :=
  let base := topValues * akValues
  suitDigit r.top.clubs r.ak.clubs + base * (suitDigit r.top.diamonds r.ak.diamonds +
    base * (suitDigit r.top.hearts r.ak.hearts + base * suitDigit r.top.spades r.ak.spades))

/-- The honours a key stands for. -/
def Honours.ofKey (k : Nat) : Honours :=
  let base := topValues * akValues
  let digit (n : Nat) := k / base ^ n % base
  ⟨⟨digit 0 / akValues, digit 1 / akValues, digit 2 / akValues, digit 3 / akValues⟩,
    ⟨digit 0 % akValues, digit 1 % akValues, digit 2 % akValues, digit 3 % akValues⟩⟩

theorem Honours.key_lt (r : Honours) : r.key < keyCount := by
  simp only [key, keyCount, suitDigit, topValues, akValues]
  omega

/-- A class's honours: as keys where `Honours.ofKey` gives them back, and the
rest as they are. -/
structure KeyedHonours where
  keys : List Nat
  rest : List Honours

def KeyedHonours.of (hs : List Honours) : KeyedHonours :=
  ⟨hs.filterMap fun r => if Honours.ofKey r.key == r then some r.key else none,
    hs.filter fun r => Honours.ofKey r.key != r⟩

theorem KeyedHonours.lt_of_mem {hs : List Honours} {k : Nat} (h : k ∈ (of hs).keys) : k < keyCount := by
  simp only [of, List.mem_filterMap] at h
  obtain ⟨r, -, hr⟩ := h
  split at hr
  · cases hr; exact r.key_lt
  · cases hr

theorem KeyedHonours.exists_iff (hs : List Honours) (P : Honours → Prop) :
    (∃ r ∈ hs, P r) ↔ (∃ k ∈ (of hs).keys, P (Honours.ofKey k)) ∨ ∃ r ∈ (of hs).rest, P r := by
  simp only [of, List.mem_filterMap, List.mem_filter]
  constructor
  · rintro ⟨r, hr, hp⟩
    by_cases hk : Honours.ofKey r.key = r
    · exact Or.inl ⟨r.key, ⟨r, hr, by simp [hk]⟩, by rw [hk]; exact hp⟩
    · exact Or.inr ⟨r, ⟨hr, by simpa using hk⟩, hp⟩
  · rintro (⟨k, ⟨r, hr, hk⟩, hp⟩ | ⟨r, ⟨hr, -⟩, hp⟩)
    · split at hk
      · rename_i he
        cases hk
        exact ⟨r, hr, (beq_iff_eq.mp he) ▸ hp⟩
      · cases hk
    · exact ⟨r, hr, hp⟩

/-- Each class's honours as keys, by its index, worked out the first time
they are asked. -/
def keyedTable : Array (Thunk KeyedHonours) :=
  (Array.range HandClass.all.size).map fun i => Thunk.mk fun _ => KeyedHonours.of (honoursOf i)

/-- The honours of the class at index `i`, as keys. -/
def keyedOf (i : Nat) : KeyedHonours := ((keyedTable[i]?).map Thunk.get).getD (KeyedHonours.of [])

theorem keyedOf_eq (i : Nat) : keyedOf i = KeyedHonours.of (honoursOf i) := by
  unfold keyedOf keyedTable
  by_cases hi : i < HandClass.all.size
  · simp [hi, thunk_get]
  · have : honoursOf i = [] := by
      have hn : HandClass.all[i]? = none := Array.getElem?_eq_none (by omega)
      simp [honoursOf, honoursTable, hn]
    simp [hi, this]

namespace Term

/-- Does a hand of class `c` with honours `r` meet the term? -/
def holdsWith (t : Term) (c : HandClass) (r : Honours) : Bool :=
  t.holds c && t.placed.all fun (m, rg) => rg.contains (m.read r)

theorem holdsWith_of (t : Term) (c : HandClass) (p : Placement) :
    t.holdsWith c (Honours.of p) = t.holdsAt c p := by
  simp [holdsWith, holdsAt, Placed.read_of]

end Term

namespace Constraint

/-- Does a hand of class `c` with honours `r` meet the constraint? -/
def holdsWith (k : Constraint) (c : HandClass) (r : Honours) : Bool := k.terms.any (·.holdsWith c r)

theorem holdsWith_of (k : Constraint) (c : HandClass) (p : Placement) :
    k.holdsWith c (Honours.of p) = k.holdsAt c p := by
  simp [holdsWith, holdsAt, Term.holdsWith_of]

end Constraint

end Bid
