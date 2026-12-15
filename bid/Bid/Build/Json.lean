/-!
# JSON

In: a JSON value whose objects keep their keys in the order written.
Out: its text, compact (`{"a":1,"b":[2,3]}`) or spaced (`{"a": 1, "b": [2, 3]}`),
strings escaping `"`, `\` and control characters and leaving every other
character as it is; or `pretty`, as Python's `json.dumps(indent=2)` writes it:
one item a line, indented two spaces a level, every character outside printable
ASCII escaped. Also how a JSON reader reads a string (`readString`), which
`Build/JsonLemmas.lean` holds both writers to.
-/

namespace Bid.Build

inductive Json where
  | null
  | bool (b : Bool)
  | int (n : Int)
  | str (s : String)
  | arr (xs : List Json)
  | obj (kvs : List (String × Json))
  deriving Inhabited

namespace Json

mutual
def decEq : (a b : Json) → Decidable (a = b)
  | .null, .null => isTrue rfl
  | .bool a, .bool b => if h : a = b then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .int a, .int b => if h : a = b then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .str a, .str b => if h : a = b then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .arr a, .arr b =>
    match decEqList a b with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (by intro e; cases e; exact h rfl)
  | .obj a, .obj b =>
    match decEqObj a b with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (by intro e; cases e; exact h rfl)
  | .null, .bool _ | .null, .int _ | .null, .str _ | .null, .arr _ | .null, .obj _
  | .bool _, .null | .bool _, .int _ | .bool _, .str _ | .bool _, .arr _ | .bool _, .obj _
  | .int _, .null | .int _, .bool _ | .int _, .str _ | .int _, .arr _ | .int _, .obj _
  | .str _, .null | .str _, .bool _ | .str _, .int _ | .str _, .arr _ | .str _, .obj _
  | .arr _, .null | .arr _, .bool _ | .arr _, .int _ | .arr _, .str _ | .arr _, .obj _
  | .obj _, .null | .obj _, .bool _ | .obj _, .int _ | .obj _, .str _ | .obj _, .arr _ =>
    isFalse nofun
def decEqList : (a b : List Json) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ | _ :: _, [] => isFalse nofun
  | x :: xs, y :: ys =>
    match decEq x y, decEqList xs ys with
    | isTrue h, isTrue t => isTrue (h ▸ t ▸ rfl)
    | isFalse h, _ => isFalse (by intro e; cases e; exact h rfl)
    | _, isFalse t => isFalse (by intro e; cases e; exact t rfl)
def decEqObj : (a b : List (String × Json)) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ | _ :: _, [] => isFalse nofun
  | (k, x) :: xs, (l, y) :: ys =>
    if hk : k = l then
      match decEq x y, decEqObj xs ys with
      | isTrue h, isTrue t => isTrue (hk ▸ h ▸ t ▸ rfl)
      | isFalse h, _ => isFalse (by intro e; cases e; exact h rfl)
      | _, isFalse t => isFalse (by intro e; cases e; exact t rfl)
    else isFalse (by intro e; cases e; exact hk rfl)
end

instance : DecidableEq Json := decEq

def hexDigit (n : Nat) : Char := "0123456789abcdef".toList.getD (n % 16) '0'

/-- `c` inside a JSON string. -/
def escapeChar (c : Char) : String :=
  match c with
  | '"' => "\\\""
  | '\\' => "\\\\"
  | '\n' => "\\n"
  | '\r' => "\\r"
  | '\t' => "\\t"
  | '\x08' => "\\b"
  | '\x0c' => "\\f"
  | c =>
    if c.toNat < 0x20 then
      "\\u00" ++ (String.singleton (hexDigit (c.toNat / 16))) ++ (String.singleton (hexDigit c.toNat))
    else String.singleton c

def quote (s : String) : String := "\"" ++ String.join (s.toList.map escapeChar) ++ "\""

/-- The text of `j`: compact, or with a space after each `,` and `:`. -/
def render (j : Json) (spaced : Bool := false) : String :=
  let comma := if spaced then ", " else ","
  let colon := if spaced then ": " else ":"
  match j with
  | null => "null"
  | bool b => if b then "true" else "false"
  | int n => toString n
  | str s => quote s
  | arr xs => "[" ++ comma.intercalate (xs.attach.map fun ⟨x, _⟩ => render x spaced) ++ "]"
  | obj kvs => "{" ++ comma.intercalate (kvs.attach.map fun ⟨(k, v), _⟩ => quote k ++ colon ++ render v spaced) ++ "}"
termination_by j
decreasing_by
  all_goals simp_wf
  all_goals rename_i h; have := List.sizeOf_lt_of_mem h; simp at this ⊢; omega

/-- `c` inside a JSON string, everything outside printable ASCII escaped as
`\uXXXX` (a pair of them past the first 65,536). -/
def escapeAscii (c : Char) : String :=
  let u (n : Nat) : String := "\\u" ++ String.ofList ((List.range 4).reverse.map fun i => hexDigit (n / 16 ^ i))
  if c == '"' || c == '\\' || c.toNat < 0x20 then escapeChar c
  else if c.toNat < 0x7f then String.singleton c
  else if c.toNat < 0x10000 then u c.toNat
  else
    let v := c.toNat - 0x10000
    u (0xd800 + v / 0x400) ++ u (0xdc00 + v % 0x400)

/-- `s` as a JSON string, everything outside printable ASCII escaped. -/
def quoteAscii (s : String) : String := "\"" ++ String.join (s.toList.map escapeAscii) ++ "\""

/-- The text of `j` as `json.dumps(j, indent=2)` writes it, `depth` levels in. -/
def pretty (j : Json) (depth : Nat := 0) : String :=
  let pad (n : Nat) := "\n" ++ String.ofList (List.replicate (2 * n) ' ')
  match j with
  | str s => quoteAscii s
  | arr [] => "[]"
  | obj [] => "{}"
  | arr (x :: xs) => "[" ++ ",".intercalate ((x :: xs).attach.map fun ⟨y, _⟩ => pad (depth + 1) ++ pretty y (depth + 1)) ++
      pad depth ++ "]"
  | obj (kv :: kvs) =>
    "{" ++ ",".intercalate ((kv :: kvs).attach.map fun ⟨(k, v), _⟩ => pad (depth + 1) ++ quoteAscii k ++ ": " ++
      pretty v (depth + 1)) ++ pad depth ++ "}"
  | j => render j
termination_by j
decreasing_by
  all_goals simp_wf
  all_goals rename_i h; have := List.sizeOf_lt_of_mem h; simp at this ⊢; omega

/-- The value of a hex digit, either case. -/
def hexValue (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- Four hex digits, and what follows them. -/
def readHex4 : List Char → Option (Nat × List Char)
  | a :: b :: c :: d :: r => do
    let a ← hexValue a
    let b ← hexValue b
    let c ← hexValue c
    let d ← hexValue d
    return (((a * 16 + b) * 16 + c) * 16 + d, r)
  | _ => none

/-- The first character of a JSON string's text as a JSON reader reads it
(RFC 8259), and what follows: an escape, `\uXXXX` with a pair of them for a
character past the first 65,536, or a character as it is. None at the
closing quote, a control character, or an escape JSON does not have. -/
def readChar : List Char → Option (Char × List Char)
  | '\\' :: e :: r =>
    match e with
    | '"' => some ('"', r)
    | '\\' => some ('\\', r)
    | '/' => some ('/', r)
    | 'b' => some ('\x08', r)
    | 'f' => some ('\x0c', r)
    | 'n' => some ('\n', r)
    | 'r' => some ('\r', r)
    | 't' => some ('\t', r)
    | 'u' => do
      let (n, r) ← readHex4 r
      if n < 0xd800 || 0xe000 ≤ n then some (Char.ofNat n, r)
      else if n < 0xdc00 then
        match r with
        | '\\' :: 'u' :: r => do
          let (m, r) ← readHex4 r
          if 0xdc00 ≤ m && m < 0xe000 then some (Char.ofNat (0x10000 + (n - 0xd800) * 0x400 + (m - 0xdc00)), r)
          else none
        | _ => none
      else none
    | _ => none
  | c :: r => if c == '"' || c == '\\' || c.toNat < 0x20 then none else some (c, r)
  | [] => none

/-- A JSON string's characters as a JSON reader reads them, up to its
closing quote, and what follows that; `fuel` bounds how many it reads. -/
def readBody : Nat → List Char → Option (List Char × List Char)
  | 0, _ => none
  | fuel + 1, cs =>
    if cs.head? == some '"' then some ([], cs.drop 1)
    else do
      let (c, r) ← readChar cs
      let (more, r) ← readBody fuel r
      return (c :: more, r)

/-- A JSON string as a JSON reader reads it, from its opening quote: its
characters, and what follows its closing quote. -/
def readString : List Char → Option (List Char × List Char)
  | '"' :: r => readBody r.length r
  | _ => none

/-- A list of strings. -/
def strs (xs : List String) : Json := arr (xs.map str)

end Json

end Bid.Build
