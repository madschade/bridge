/-!
# JSON

In: a JSON value whose objects keep their keys in the order written.
Out: its text, compact (`{"a":1,"b":[2,3]}`) or spaced (`{"a": 1, "b": [2, 3]}`),
strings escaping `"`, `\` and control characters and leaving every other
character as it is; or `pretty`, as Python's `json.dumps(indent=2)` writes it:
one item a line, indented two spaces a level, every character outside printable
ASCII escaped.
-/

namespace Bid.Build

inductive Json where
  | null
  | bool (b : Bool)
  | int (n : Int)
  | str (s : String)
  | arr (xs : List Json)
  | obj (kvs : List (String × Json))
  deriving Inhabited, BEq

namespace Json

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
partial def render (j : Json) (spaced : Bool := false) : String :=
  let comma := if spaced then ", " else ","
  let colon := if spaced then ": " else ":"
  match j with
  | null => "null"
  | bool b => if b then "true" else "false"
  | int n => toString n
  | str s => quote s
  | arr xs => "[" ++ comma.intercalate (xs.map (render · spaced)) ++ "]"
  | obj kvs => "{" ++ comma.intercalate (kvs.map fun (k, v) => quote k ++ colon ++ render v spaced) ++ "}"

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

/-- The text of `j` as `json.dumps(j, indent=2)` writes it, `depth` levels in. -/
partial def pretty (j : Json) (depth : Nat := 0) : String :=
  let pad (n : Nat) := "\n" ++ String.ofList (List.replicate (2 * n) ' ')
  let q (s : String) := "\"" ++ String.join (s.toList.map escapeAscii) ++ "\""
  match j with
  | str s => q s
  | arr [] => "[]"
  | obj [] => "{}"
  | arr xs => "[" ++ ",".intercalate (xs.map fun x => pad (depth + 1) ++ pretty x (depth + 1)) ++ pad depth ++ "]"
  | obj kvs =>
    "{" ++ ",".intercalate (kvs.map fun (k, v) => pad (depth + 1) ++ q k ++ ": " ++ pretty v (depth + 1)) ++
      pad depth ++ "}"
  | j => render j

/-- A list of strings. -/
def strs (xs : List String) : Json := arr (xs.map str)

end Json

end Bid.Build
