import Bid.Build.Json

/-!
`Json`'s strings proved escaped as JSON reads them: a JSON reader (`readString`,
RFC 8259) reads the string `render` writes back as the string, and what
follows as it is (`readString_quote`); likewise the strings `pretty` writes,
every character outside printable ASCII escaped (`readString_quoteAscii`).
`render` and `pretty` are total, by structural recursion.

- `readChar_escapeChar`, `readChar_escapeAscii`: each character, escaped, reads
  back as itself; a surrogate pair as the character past the first 65,536
  (`readChar_pair`).
- `readBody_enc`: characters each so written, then the closing quote, read
  back as those characters.
-/

namespace Bid.Build.Json

theorem hexValue_hexDigit (n : Nat) : hexValue (hexDigit n) = some (n % 16) := by
  have h : n % 16 < 16 := Nat.mod_lt _ (by decide)
  have : ∀ k < 16, hexValue ("0123456789abcdef".toList.getD k '0') = some k := by decide
  exact this _ h

theorem toList_join (l : List String) : (String.join l).toList = l.flatMap String.toList := by
  induction l with
  | nil => simp [String.join]
  | cons a l ih => simp [String.join_cons, ih]

theorem hexValue_zero : hexValue '0' = some 0 := by decide

theorem readHex4_hex (a b c d : Nat) (rest : List Char) :
    readHex4 (hexDigit a :: hexDigit b :: hexDigit c :: hexDigit d :: rest) =
      some ((((a % 16) * 16 + b % 16) * 16 + c % 16) * 16 + d % 16, rest) := by
  simp [readHex4, hexValue_hexDigit]

/-- A character JSON writes as it is reads back as itself. -/
theorem readChar_plain {c : Char} (h1 : c ≠ '"') (h2 : c ≠ '\\') (h3 : ¬c.toNat < 0x20) (rest : List Char) :
    readChar (c :: rest) = some (c, rest) := by
  have : (c == '"' || c == '\\' || decide (c.toNat < 0x20)) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    exact ⟨⟨h1, h2⟩, h3⟩
  unfold readChar
  split
  · rename_i heq; simp only [List.cons.injEq] at heq; exact absurd heq.1 h2
  · rename_i heq; simp only [List.cons.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq; simp [this]
  · cases ‹c :: rest = []›

theorem readChar_escapeChar (c : Char) (rest : List Char) : readChar ((escapeChar c).toList ++ rest) = some (c, rest) := by
  unfold escapeChar
  split
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rename_i h1 h2 h3 h4 h5 h6 h7
    split
    · rename_i hc
      have e : ("\\u00" ++ String.singleton (hexDigit (c.toNat / 16)) ++ String.singleton (hexDigit c.toNat)).toList =
          ['\\', 'u', hexDigit 0, hexDigit 0, hexDigit (c.toNat / 16), hexDigit c.toNat] := by simp [hexDigit]
      rw [e]
      simp only [List.cons_append, List.nil_append, readChar]
      rw [readHex4_hex]
      have hn : (((0 % 16) * 16 + 0 % 16) * 16 + c.toNat / 16 % 16) * 16 + c.toNat % 16 = c.toNat := by omega
      simp only [hn, bind, Option.bind, show c.toNat < 0xd800 by omega, decide_true, Bool.true_or, ↓reduceIte,
        Char.ofNat_toNat]
    · rename_i hc
      simp only [String.toList_singleton, List.cons_append, List.nil_append]
      exact readChar_plain (fun h => h1 h) (fun h => h2 h) hc rest
theorem char_valid (c : Char) : c.toNat < 0xd800 ∨ (0xdfff < c.toNat ∧ c.toNat < 0x110000) := by
  have := c.valid
  simp only [UInt32.isValidChar, Nat.isValidChar] at this
  exact this

theorem u_toList (n : Nat) :
    ("\\u" ++ String.ofList ((List.range 4).reverse.map fun i => hexDigit (n / 16 ^ i))).toList =
      ['\\', 'u', hexDigit (n / 4096), hexDigit (n / 256), hexDigit (n / 16), hexDigit n] := by
  simp [List.range_succ]

theorem readHex4_u (n : Nat) (hn : n < 0x10000) (rest : List Char) :
    readHex4 (hexDigit (n / 4096) :: hexDigit (n / 256) :: hexDigit (n / 16) :: hexDigit n :: rest) = some (n, rest) := by
  rw [readHex4_hex]
  congr 2
  omega

theorem readChar_pair (hi lo : Nat) (h1 : 0xd800 ≤ hi) (h2 : hi < 0xdc00) (h3 : 0xdc00 ≤ lo) (h4 : lo < 0xe000)
    (rest : List Char) :
    readChar ('\\' :: 'u' :: hexDigit (hi / 4096) :: hexDigit (hi / 256) :: hexDigit (hi / 16) :: hexDigit hi ::
      '\\' :: 'u' :: hexDigit (lo / 4096) :: hexDigit (lo / 256) :: hexDigit (lo / 16) :: hexDigit lo :: rest) =
      some (Char.ofNat (0x10000 + (hi - 0xd800) * 0x400 + (lo - 0xdc00)), rest) := by
  simp only [readChar]
  rw [readHex4_u _ (by omega)]
  have hs : (decide (hi < 0xd800) || decide (0xe000 ≤ hi)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  simp only [bind, Option.bind, hs, Bool.false_eq_true, ↓reduceIte, h2]
  rw [readHex4_u _ (by omega)]
  have hs3 : (decide (0xdc00 ≤ lo) && decide (lo < 0xe000)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [hs3, ↓reduceIte]

theorem readChar_escapeAscii (c : Char) (rest : List Char) :
    readChar ((escapeAscii c).toList ++ rest) = some (c, rest) := by
  unfold escapeAscii
  dsimp only
  split
  · exact readChar_escapeChar c rest
  · rename_i h0
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at h0
    split
    · simp only [String.toList_singleton, List.cons_append, List.nil_append]
      exact readChar_plain h0.1.1 h0.1.2 h0.2 rest
    · rename_i h1
      split
      · rename_i h2
        rw [u_toList]
        simp only [List.cons_append, List.nil_append, readChar]
        rw [readHex4_u _ h2]
        have hv := char_valid c
        have hs : (decide (c.toNat < 0xd800) || decide (0xe000 ≤ c.toNat)) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        simp only [bind, Option.bind, hs, ↓reduceIte, Char.ofNat_toNat]
      · rename_i h2
        rw [String.toList_append, u_toList, u_toList]
        have hv := char_valid c
        have := readChar_pair (0xd800 + (c.toNat - 0x10000) / 0x400) (0xdc00 + (c.toNat - 0x10000) % 0x400)
          (by omega) (by omega) (by omega) (by omega) rest
        simp only [List.cons_append, List.nil_append] at this ⊢
        rw [this]
        have hc : 0x10000 + (0xd800 + (c.toNat - 0x10000) / 0x400 - 0xd800) * 0x400 +
            (0xdc00 + (c.toNat - 0x10000) % 0x400 - 0xdc00) = c.toNat := by omega
        rw [hc, Char.ofNat_toNat]

/-- Characters each written by `enc`, then the closing quote, read back as
those characters, with what follows. -/
theorem readBody_enc (enc : Char → List Char) (henc : ∀ c rest, readChar (enc c ++ rest) = some (c, rest)) :
    ∀ (cs : List Char) (fuel : Nat) (rest : List Char), cs.length + 1 ≤ fuel →
      readBody fuel (cs.flatMap enc ++ '"' :: rest) = some (cs, rest)
  | [], fuel + 1, rest, _ => by simp [readBody]
  | c :: cs, fuel + 1, rest, h => by
    have hc := henc c (cs.flatMap enc ++ '"' :: rest)
    have hhead : (enc c ++ (cs.flatMap enc ++ '"' :: rest)).head? ≠ some '"' := by
      intro he
      cases hl : enc c ++ (cs.flatMap enc ++ '"' :: rest) with
      | nil => rw [hl] at hc; simp [readChar] at hc
      | cons x t =>
        rw [hl] at he hc; simp only [List.head?_cons, Option.some.injEq] at he; subst he
        simp [readChar] at hc
    rw [readBody]
    simp only [List.flatMap_cons, List.append_assoc] at hhead ⊢
    simp only [hhead, beq_iff_eq, ↓reduceIte, bind, Option.bind, hc]
    rw [readBody_enc enc henc cs fuel rest (by simp at h; omega)]
    rfl

theorem length_le_flatMap (enc : Char → List Char) (henc : ∀ c rest, readChar (enc c ++ rest) = some (c, rest)) :
    ∀ cs : List Char, cs.length ≤ (cs.flatMap enc).length
  | [] => by simp
  | c :: cs => by
    have : enc c ≠ [] := by intro he; have := henc c []; rw [he] at this; simp [readChar] at this
    have : 0 < (enc c).length := by
      cases h : enc c with
      | nil => exact absurd h this
      | cons => simp
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have := length_le_flatMap enc henc cs
    omega

theorem readString_enc (enc : Char → List Char) (henc : ∀ c rest, readChar (enc c ++ rest) = some (c, rest))
    (cs rest : List Char) : readString ('"' :: (cs.flatMap enc ++ '"' :: rest)) = some (cs, rest) := by
  simp only [readString]
  apply readBody_enc enc henc
  have := length_le_flatMap enc henc cs
  simp only [List.length_append, List.length_cons]
  omega

/-- A JSON reader reads `quote s` back as `s`, and what follows as it is. -/
theorem readString_quote (s : String) (rest : List Char) :
    readString ((quote s).toList ++ rest) = some (s.toList, rest) := by
  have h := readString_enc (fun c => (escapeChar c).toList) readChar_escapeChar s.toList rest
  rw [← h]
  simp [quote, List.flatMap_map]

/-- A JSON reader reads `quoteAscii s`, the strings `pretty` writes, back as
`s`, and what follows as it is. -/
theorem readString_quoteAscii (s : String) (rest : List Char) :
    readString ((quoteAscii s).toList ++ rest) = some (s.toList, rest) := by
  have h := readString_enc (fun c => (escapeAscii c).toList) readChar_escapeAscii s.toList rest
  rw [← h]
  simp [quoteAscii, List.flatMap_map]

end Bid.Build.Json
