import Bid.Hands.Constraint
import Bid.Hands.Universe

/-!
Masks: sets of hand classes, as a natural number with bit `i` set for
`HandClass.all[i]`. `Constraint.mask` is the classes a constraint holds for, and is
proved to be exactly that; AND and OR of constraints are AND and OR of masks.
-/

namespace Bid


namespace Mask

/-- How many bits `fromBits` reads one at a time, into a number small enough
to be held unboxed. -/
def wordSize : Nat := 32

/-- The number whose bit `i` is `bits[lo + i]`, for `i < len`, read bit by
bit, with arithmetic on small numbers. -/
def word (bits : Array Bool) (lo : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (bits.getD lo false).toNat ||| 2 * word bits (lo + 1) n

theorem testBit_word (bits : Array Bool) (lo len i : Nat) :
    (word bits lo len).testBit i = (decide (i < len) && bits.getD (lo + i) false) := by
  induction len generalizing lo i with
  | zero => simp [word]
  | succ n ih =>
    rw [word, show 2 * word bits (lo + 1) n = word bits (lo + 1) n <<< 1 by
      rw [Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm], Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero => cases bits.getD lo false <;> simp
    | succ i =>
      rw [Nat.add_sub_cancel, ih (lo + 1) i, show lo + 1 + i = lo + (i + 1) by omega]
      cases h : bits.getD lo false <;> simp [Nat.testBit_succ, Nat.succ_le_succ_iff]

/-- The mask whose bit `i` is `bits[lo + i]`, for `i < len`: built from its two
halves down to `wordSize` bits, so each step joins two numbers instead of
rebuilding a whole one. -/
def fromBits (bits : Array Bool) (lo len : Nat) : Nat :=
  if _h : len ≤ wordSize then word bits lo len
  else
    let half := len / 2
    fromBits bits lo half ||| (fromBits bits (lo + half) (len - half) <<< half)
termination_by len
decreasing_by all_goals (simp [wordSize] at _h; omega)

theorem testBit_fromBits (bits : Array Bool) (lo len i : Nat) :
    (fromBits bits lo len).testBit i = (decide (i < len) && bits.getD (lo + i) false) := by
  induction len using Nat.strongRecOn generalizing lo i with
  | _ len ih =>
    unfold fromBits
    split
    · exact testBit_word bits lo len i
    · rename_i h
      simp only [wordSize] at h
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, ih (len / 2) (by omega), ih (len - len / 2) (by omega)]
      by_cases hi : i < len / 2
      · have : ¬ (i ≥ len / 2) := by omega
        simp [hi, this, show i < len by omega]
      · have hge : i ≥ len / 2 := by omega
        have e : lo + len / 2 + (i - len / 2) = lo + i := by omega
        simp only [hi, decide_false, Bool.false_and, hge, decide_true, Bool.true_and, Bool.false_or, e]
        congr 1
        simp only [decide_eq_decide]
        omega

/-- The mask whose bit `i` is `bits[i]`. -/
def ofArray (bits : Array Bool) : Nat := fromBits bits 0 bits.size

theorem testBit_ofArray (bits : Array Bool) (i : Nat) :
    (ofArray bits).testBit i = (decide (i < bits.size) && bits.getD i false) := by
  simp [ofArray, testBit_fromBits]

/-- The bits of `m` below `len`, as an array: read off its two halves, so each
step splits a number instead of shifting the whole of it. -/
def toBits (m len : Nat) : Array Bool :=
  if _h : len ≤ 64 then Array.ofFn fun (j : Fin len) => m.testBit j
  else
    let half := len / 2
    toBits (m % 2 ^ half) half ++ toBits (m >>> half) (len - half)
termination_by len
decreasing_by all_goals omega

theorem size_toBits (m len : Nat) : (toBits m len).size = len := by
  induction len using Nat.strongRecOn generalizing m with
  | _ len ih =>
    unfold toBits
    split
    · simp
    · rename_i h
      rw [Array.size_append, ih _ (by omega), ih _ (by omega)]
      omega

theorem getD_toBits (m len i : Nat) :
    (toBits m len).getD i false = (decide (i < len) && m.testBit i) := by
  induction len using Nat.strongRecOn generalizing m i with
  | _ len ih =>
    unfold toBits
    split
    · by_cases hi : i < len <;> simp [Array.getD, hi]
    · rename_i h
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append, size_toBits]
      by_cases hi : i < len / 2
      · simp only [hi, ↓reduceIte]
        have := ih (len / 2) (by omega) (m % 2 ^ (len / 2)) i
        simp only [Array.getD_eq_getD_getElem?] at this
        rw [this]
        simp [hi, show i < len by omega, Nat.testBit_mod_two_pow]
      · simp only [hi, ↓reduceIte]
        have := ih (len - len / 2) (by omega) (m >>> (len / 2)) (i - len / 2)
        simp only [Array.getD_eq_getD_getElem?] at this
        rw [this, Nat.testBit_shiftRight]
        have e : len / 2 + (i - len / 2) = i := by omega
        rw [e]
        congr 1
        simp only [decide_eq_decide]
        omega

/-- `toBits m len` appended to `acc`: each piece is pushed onto the one array
instead of joining arrays at every step. -/
def toBitsOnto (m len : Nat) (acc : Array Bool) : Array Bool :=
  if _h : len ≤ 64 then acc ++ Array.ofFn fun (j : Fin len) => m.testBit j
  else
    let half := len / 2
    toBitsOnto (m >>> half) (len - half) (toBitsOnto (m % 2 ^ half) half acc)
termination_by len
decreasing_by all_goals omega

theorem toBitsOnto_eq (m len : Nat) (acc : Array Bool) :
    toBitsOnto m len acc = acc ++ toBits m len := by
  induction len using Nat.strongRecOn generalizing m acc with
  | _ len ih =>
    unfold toBitsOnto toBits
    split
    · rfl
    · rw [ih _ (by omega), ih _ (by omega), Array.append_assoc]

/-- `toBits` as the compiled code runs it. -/
def toBitsFast (m len : Nat) : Array Bool := toBitsOnto m len (Array.emptyWithCapacity len)

@[csimp] theorem toBits_eq_toBitsFast : @toBits = @toBitsFast := by
  funext m len
  rw [toBitsFast, toBitsOnto_eq]
  simp

/-- The bits of `m` below `len` that are set, in order. -/
def members (m len : Nat) : Array Nat := ((List.range len).filter (m.testBit ·)).toArray

/-- `lo +` each set bit of `m` below `len`, appended to `acc`: read off its two
halves, a half with no bit set skipped whole. -/
def membersOnto (m lo len : Nat) (acc : Array Nat) : Array Nat :=
  if m == 0 then acc
  else if _h : len ≤ 64 then
    (List.range len).foldl (init := acc) fun a j => if m.testBit j then a.push (lo + j) else a
  else
    let half := len / 2
    membersOnto (m >>> half) (lo + half) (len - half) (membersOnto (m % 2 ^ half) lo half acc)
termination_by len
decreasing_by all_goals omega

theorem foldl_push_filter (m lo : Nat) (xs : List Nat) (acc : Array Nat) :
    xs.foldl (init := acc) (fun a j => if m.testBit j then a.push (lo + j) else a) =
      acc ++ ((xs.filter (m.testBit ·)).map (lo + ·)).toArray := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.filter_cons]
    by_cases hx : m.testBit x
    · simp [hx, ih]
    · simp [hx, ih]

theorem membersOnto_eq (m lo len : Nat) (acc : Array Nat) :
    membersOnto m lo len acc = acc ++ ((((List.range len).filter (m.testBit ·)).map (lo + ·))).toArray := by
  induction len using Nat.strongRecOn generalizing m lo acc with
  | _ len ih =>
    unfold membersOnto
    split
    · rename_i h0
      have : m = 0 := by simpa using h0
      subst this
      simp
    · split
      · exact foldl_push_filter m lo _ acc
      · rename_i h
        rw [ih _ (by omega), ih _ (by omega), Array.append_assoc]
        congr 1
        rw [List.append_toArray]
        apply congrArg List.toArray
        have hr : List.range len = List.range (len / 2) ++ (List.range (len - len / 2)).map (len / 2 + ·) := by
          conv => lhs; rw [show len = len / 2 + (len - len / 2) by omega]
          exact List.range_add
        rw [hr, List.filter_append, List.map_append]
        congr 1
        · congr 1
          apply List.filter_congr
          intro j hj
          rw [List.mem_range] at hj
          simp [Nat.testBit_mod_two_pow, hj]
        · rw [List.filter_map, List.map_map]
          congr 1
          · funext j
            simp only [Function.comp_apply]
            omega
          · apply List.filter_congr
            intro j _
            simp [Nat.testBit_shiftRight]

/-- `members` as the compiled code runs it. -/
def membersFast (m len : Nat) : Array Nat := membersOnto m 0 len #[]

@[csimp] theorem members_eq_membersFast : @members = @membersFast := by
  funext m len
  rw [membersFast, membersOnto_eq, members]
  simp

/-- The mask of a test run on each of `0, …, n - 1`. -/
theorem testBit_ofArray_range (n : Nat) (f : Nat → Bool) (i : Nat) :
    (ofArray ((Array.range n).map f)).testBit i = (decide (i < n) && f i) := by
  rw [testBit_ofArray]
  by_cases h : i < n <;> simp [h, Array.getD_eq_getD_getElem?]

end Mask

namespace Constraint

/-- The hand classes the constraint holds for. -/
def mask (k : Constraint) : Nat := Mask.ofArray (HandClass.all.map k.holds)

theorem testBit_mask (k : Constraint) (i : Nat) :
    k.mask.testBit i = (HandClass.all[i]?.map k.holds).getD false := by
  rw [mask, Mask.testBit_ofArray]
  by_cases h : i < HandClass.all.size <;> simp [h, Array.getD_eq_getD_getElem?]

theorem mask_conjoin (a b : Constraint) : (a.conjoin b).mask = a.mask &&& b.mask := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, testBit_mask, testBit_mask, testBit_mask]
  cases HandClass.all[i]? <;> simp [holds_conjoin]

theorem mask_disjoin (a b : Constraint) : (a.disjoin b).mask = a.mask ||| b.mask := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, testBit_mask, testBit_mask, testBit_mask]
  cases HandClass.all[i]? <;> simp [holds_disjoin]

end Constraint


namespace Mask

/-- The mask with bits `0, …, n - 1`. -/
def below (n : Nat) : Nat := 2 ^ n - 1

theorem testBit_below (n i : Nat) : (below n).testBit i = decide (i < n) :=
  Nat.testBit_two_pow_sub_one n i

/-- Every hand class. -/
def full : Nat := below HandClass.all.size

theorem testBit_full (i : Nat) : full.testBit i = decide (i < HandClass.all.size) :=
  testBit_below _ i

end Mask

end Bid
