import Bid

/-!
`lake exe bidcases <system dir> <file>`: test cases that reach every position
of a system and every call made there, for holding the Python and TypeScript
bidders to `bidc bid` (`just runtimes`).

In: a system's folder, and the file to write. Out: one line a case: an auction as
`bidc bid` reads it (`-` for the opening position), a tab, a hand of thirteen
cards, a tab, and the call `bidc bid` answers there with that hand.

The positions are walked as the graph is (`Bid.Build.build`): depth first from
the opening position, a position worked out once per slot (`Build.key`,
`situationKey`), stopping where the auction is over, where nobody has opened,
and at the system's depth. At each, every call offered gets one hand that
makes it: the first class that shows the call (`shownBy`), at the first
placement of its honours that takes it (`pickAny`), as cards (`witnessAt`).
A call no hand the deck allows makes gets no case; how many is printed.
-/

namespace Bid.Cases

open Bid Bid.Surface Bid.Build Bid.Classes

/-- Honour sets for the suits left, of lengths `ns`, that hold `want`
between them, each suit's ace, king and queen as `p` places them. -/
def searchAt (p : Placement) : List (Suit × Nat) → Strength → Option (List Card)
  | [], want => if want == ⟨0, 0, 0⟩ then some [] else none
  | (s, n) :: rest, want =>
    honourSets.findSome? fun held =>
      let has (r : Rank) (b : Nat) := held.contains r == (p.get s &&& b != 0)
      let t := strengthOf held
      if has .ace Held.ace && has .king Held.king && has .queen Held.queen &&
          held.length ≤ n && n - held.length ≤ Strength.spots && t.hcp ≤ want.hcp && t.aces ≤ want.aces &&
          t.kings ≤ want.kings then
        (searchAt p rest ⟨want.hcp - t.hcp, want.aces - t.aces, want.kings - t.kings⟩).map (suitCards s n held ++ ·)
      else none

/-- A hand of class `c` with its honours at `p`, found by search. -/
def witnessAt (c : HandClass) (p : Placement) : Option (List Card) :=
  searchAt p (Suit.all.map fun s => (s, c.shape.get s)) ⟨c.hcp, c.aces, c.kings⟩

def rankLetter : Rank → Char
  | .two => '2' | .three => '3' | .four => '4' | .five => '5' | .six => '6' | .seven => '7'
  | .eight => '8' | .nine => '9' | .ten => 'T' | .jack => 'J' | .queen => 'Q' | .king => 'K' | .ace => 'A'

/-- A card as two letters, suit first, as `bidc bid` reads it. -/
def cardText (c : Card) : String := String.ofList [c.suit.letter, rankLetter c.rank]

/-- How many classes of a call's mask are tried for a hand that makes it. -/
def classesTried : Nat := 64

/-- A hand that makes `call` given the offers `o`, from the classes of mask
`m`; none if the first `classesTried` of them give none. -/
def handFor (o : Offers) (m : Nat) (call : Call) : Option (List Card) := Id.run do
  for i in (Mask.membersFast m HandClass.all.size).toList.take classesTried do
    let c := HandClass.all[i]!
    for p in placements c do
      if (System.pickAny o c p).map (·.call) == some call then
        if let some cards := witnessAt c p then return some cards
  return none

/-- What the walk has written: cases, and calls no hand was found for. -/
structure Tally where
  cases : Nat := 0
  missed : Nat := 0

/-- The cases at `s`, reached by `path`, and at the positions after it. -/
partial def casesFrom (sys : System) (d : Dispatch) (out : IO.FS.Handle) (seen : IO.Ref (Std.HashSet Slot))
    (tally : IO.Ref Tally) (s : State) (path : List Call) : IO Unit := do
  if s.finished || (s.standing.isNone && s.depth > 0) || s.depth ≥ sys.maxDepth then return
  let ts := sys.tiersIn d s
  let slot : Slot := (Build.key s, situationKey ts)
  if (← seen.get).contains slot then return
  seen.modify (·.insert slot)
  let holdable := s.holdable
  let o := System.offersOf s ts holdable (Thunk.mk fun _ => s.partnerBounds)
  let shows := System.shownBy o holdable holdable
  let auction := if path.isEmpty then "-" else "/".intercalate (path.map (·.segment))
  for call in o.calls do
    match handFor o (shows call) call with
    | some cards =>
      out.putStrLn s!"{auction}\t{" ".intercalate (cards.map cardText)}\t{call.segment}"
      tally.modify fun t => { t with cases := t.cases + 1 }
    | none => tally.modify fun t => { t with missed := t.missed + 1 }
    -- `bidc bid` leaves out passes before anyone opens: the position after
    -- them is the opening one, already walked.
    unless call == .pass && s.standing.isNone do
      casesFrom sys d out seen tally (System.advanceIn o shows s call) (path ++ [call])

end Bid.Cases

open Bid Bid.Surface Bid.Cases

def main (argv : List String) : IO UInt32 := do
  let [dir, to] := argv
    | IO.eprintln "usage: lake exe bidcases <system dir> <file>"; return 2
  let (program, _) ← readSystem dir (← preludeDir)
  let (sys, _) ← liftParse (translate program)
  let seen ← IO.mkRef ({} : Std.HashSet Build.Slot)
  let tally ← IO.mkRef ({} : Tally)
  IO.FS.withFile to .write fun out =>
    casesFrom sys (Dispatch.of sys.situations) out seen tally (State.start .north) []
  let t ← tally.get
  IO.println s!"wrote {to}  {t.cases} cases, {(← seen.get).size} positions; {t.missed} calls no hand makes"
  return 0
