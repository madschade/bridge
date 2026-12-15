import Bid.Surface.Text

/-!
Reading `.bid` text into lines: comments stripped, blank lines dropped, and
each line placed under the line above it that is indented less. A line deeper
than a prose line (`why`, `shows`, …) continues that line's text instead.

```
2NT  hcp 13+   priority 3
  why   Jacoby 2NT is a game-forcing raise
        that keeps the auction low.
```

is one node, `2NT  hcp 13+   priority 3`, with one child whose text is the
whole `why` sentence.
-/

namespace Bid.Surface

/-- Where a line is: its file and line number. -/
structure Loc where
  file : String
  line : Nat
  deriving Repr, Inhabited, BEq

instance : ToString Loc := ⟨fun l => s!"{l.file}:{l.line}"⟩

/-- One logical line, and the lines indented beneath it. -/
inductive Node where
  | mk (text : String) (loc : Loc) (indent : Nat) (children : List Node)
  deriving Repr, Inhabited

namespace Node

def text : Node → String | mk t .. => t
def loc : Node → Loc | mk _ l .. => l
def indent : Node → Nat | mk _ _ i _ => i
def children : Node → List Node | mk _ _ _ c => c

/-- The first word. -/
def head (n : Node) : String := (words n.text).headD ""

/-- Everything after the first word. -/
def rest (n : Node) : String :=
  match splitAt ' ' (trim n.text) with
  | [] | [_] => ""
  | _ :: more => trim (" ".intercalate more)

end Node

/-- The words whose lines are prose, and may wrap onto deeper lines. -/
def proseWords : List String := ["shows", "denies", "why", "instruction", "name", "summary"]

/-- A line without its `#` comment; a `#` inside double quotes is kept. -/
def stripComment (line : String) : String :=
  let kept := line.toList.foldl (init := (([] : List Char), false, false))
    fun (acc, quoted, done) ch =>
      if done then (acc, quoted, done)
      else if ch == '#' && !quoted then (acc, quoted, true)
      else (ch :: acc, if ch == '"' then !quoted else quoted, done)
  trimEnd (String.ofList kept.1.reverse)

/-- A line being read: its text, place and indent, and its children so far,
latest first. -/
structure Open where
  text : String
  loc : Loc
  indent : Nat
  children : List Node

def Open.close (o : Open) : Node := .mk o.text o.loc o.indent o.children.reverse

/-- Close the open lines from the innermost, down to (not including) the first
indented less than `indent`, hanging each under the one outside it. -/
def closeTo (indent : Nat) : List Open → List Node → List Open × List Node
  | [], roots => ([], roots)
  | o :: rest, roots =>
    if o.indent ≥ indent then
      match rest with
      | p :: more => closeTo indent ({ p with children := o.close :: p.children } :: more) roots
      | [] => closeTo indent [] (o.close :: roots)
    else (o :: rest, roots)
termination_by stack => stack.length

/-- Is a line that begins with `head` one whose deeper lines continue it? -/
def takesProse (text : String) : Bool :=
  proseWords.contains ((words text).headD "")

/-- What reading has made so far: the open lines, innermost first; the closed
top-level nodes, latest first; and the lines read. -/
structure ReadState where
  stack : List Open
  roots : List Node
  line : Nat

/-- Read one raw line of `file`: skip it if blank once its comment is gone;
add it to the open line above if that takes prose and this is deeper; else
close the open lines as deep as it or deeper and open it. -/
def readLine (file : String) (st : ReadState) (raw : String) : ReadState :=
  let n := st.line + 1
  let stripped := stripComment raw
  if (trim stripped).isEmpty then { st with line := n }
  else
    let indent := (stripped.toList.takeWhile (· == ' ')).length
    let content := trim stripped
    let place : ReadState :=
      let (s, r) := closeTo indent st.stack st.roots
      ⟨⟨content, ⟨file, n⟩, indent, []⟩ :: s, r, n⟩
    match st.stack with
    | top :: rest =>
      if indent > top.indent && takesProse top.text then
        ⟨{ top with text := top.text ++ " " ++ content } :: rest, st.roots, n⟩
      else place
    | [] => place

def readNodes (text : String) (file : String) : List Node :=
  let st := (splitAt '\n' text).foldl (readLine file) ⟨[], [], 0⟩
  (closeTo 0 st.stack st.roots).2.reverse

end Bid.Surface
