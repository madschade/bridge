/-!
Strings as lists of characters: trimming, splitting, replacing, and reading
numbers. Each does what the `String` function its doc names does, and is
written so proofs can evaluate it.
-/

namespace Bid.Surface

/-- `s` without the whitespace at either end, as `String.trimAscii`. -/
def trim (s : String) : String :=
  String.ofList ((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

/-- `s` without the whitespace at its end, as `String.trimAsciiEnd`. -/
def trimEnd (s : String) : String := String.ofList (s.toList.reverse.dropWhile Char.isWhitespace).reverse

/-- `cs` cut at each `sep`: the pieces between, empty ones too. -/
def cutAt (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if c = sep then [] :: cutAt sep cs
    else match cutAt sep cs with
      | p :: ps => (c :: p) :: ps
      | [] => [[c]]

/-- `s` split at each `sep`, as `String.splitOn` with a one-character
separator: the pieces between, empty ones too. -/
def splitAt (sep : Char) (s : String) : List String := (cutAt sep s.toList).map String.ofList

/-- Whether `cs` is digits with single `_` between some, as `String.isNat`;
`last` says whether a digit came just before. -/
def natChars (last : Bool) : List Char → Bool
  | [] => last
  | c :: cs =>
    if c = '_' then last && natChars false cs
    else if c.isDigit then natChars true cs
    else false

/-- The number `s` writes, as `String.toNat?`: decimal digits, `_` between
some of them ignored. -/
def natOf? (s : String) : Option Nat :=
  if natChars false s.toList then
    some (s.toList.foldl (fun n c => if c = '_' then n else n * 10 + (c.toNat - '0'.toNat)) 0)
  else none

/-- `cs` cut at each `sep`, leftmost first: the pieces between, empty ones
too. -/
def cutOn (sep : List Char) (cs : List Char) : List (List Char) :=
  if _h : sep = [] then [cs] else
  if sep <+: cs then [] :: cutOn sep (cs.drop sep.length)
  else match cs with
    | [] => [[]]
    | c :: rest => match cutOn sep rest with
      | p :: ps => (c :: p) :: ps
      | [] => [[c]]
termination_by cs.length
decreasing_by
  · have : sep.length ≠ 0 := by simpa using _h
    have : cs.length ≠ 0 := by intro e; simp_all [List.length_eq_zero_iff]
    simp; omega
  · simp_all

/-- `s` split at each `sep`, as `String.splitOn`. -/
def splitOnStr (s sep : String) : List String := (cutOn sep.toList s.toList).map String.ofList

/-- `cs` with each `pat`, leftmost first, replaced by `rep`. -/
def replaceChars (pat rep : List Char) (cs : List Char) : List Char :=
  if _h : pat = [] then cs else
  if pat <+: cs then rep ++ replaceChars pat rep (cs.drop pat.length)
  else match cs with
    | [] => []
    | c :: rest => c :: replaceChars pat rep rest
termination_by cs.length
decreasing_by
  · have : pat.length ≠ 0 := by simpa using _h
    have : cs.length ≠ 0 := by intro e; simp_all [List.length_eq_zero_iff]
    simp; omega
  · simp_all

/-- `s` with each `pat` replaced by `rep`, as `String.replace`. -/
def replaceStr (s pat rep : String) : String := String.ofList (replaceChars pat.toList rep.toList s.toList)

/-- The integer `s` writes, as `String.toInt?`: a number, perhaps after `-`. -/
def intOf? (s : String) : Option Int :=
  match s.toList with
  | '-' :: rest => (natOf? (String.ofList rest)).map Int.negOfNat
  | _ => (natOf? s).map Int.ofNat

/-- The words of `s`, split on spaces. -/
def words (s : String) : List String := (splitAt ' ' s).filter (· ≠ "")

end Bid.Surface
