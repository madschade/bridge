import Bid.Cli.Args
import Bid.Cli.Common
import Bid.Cli.Explain

/-!
`bidc bid`: the reference bidder, which generated code is held to.

In: a system, and on standard input one case a line: an auction, a tab, and a
hand as thirteen cards of two letters, suit first (`SA HT C2 …`). The auction
is written as `explain` takes it (`1H/P/1S`, `1H-P-1S`), `-` or nothing for
the opening position. Out: a line a case: the call and whether the system has
one (`1S true`; `P false` where it passes for want of one).

It answers by `System.bidAfter`: the auction replayed by `System.advance`,
then the offer the hand takes, a catch-all taking a hand no other offer
takes. Where `System.choose` gives a call, it is the same
(`System.bidAfter_of_choose`). Where there is no call, it passes.
-/

namespace Bid.Cli

open Bid Bid.Surface Bid.Build

def suitOfLetter : Char → Option Suit
  | 'C' => some .clubs | 'D' => some .diamonds | 'H' => some .hearts | 'S' => some .spades
  | _ => none

def rankOfLetter : Char → Option Rank
  | '2' => some .two | '3' => some .three | '4' => some .four | '5' => some .five
  | '6' => some .six | '7' => some .seven | '8' => some .eight | '9' => some .nine
  | 'T' => some .ten | 'J' => some .jack | 'Q' => some .queen | 'K' => some .king
  | 'A' => some .ace | _ => none

/-- A card as two letters, suit first. -/
def cardOf (text : String) : Option Card :=
  match text.toList with
  | [s, r] => do pure ⟨← suitOfLetter s, ← rankOfLetter r⟩
  | _ => none

/-- Which of the ace, king and queen a rank is, as a placement holds it. -/
def heldBit : Rank → Nat
  | .ace => Held.ace | .king => Held.king | .queen => Held.queen | _ => 0

/-- The class and placement of thirteen distinct cards. -/
def classOfCards (cards : List Card) : HandClass × Placement :=
  let inSuit (s : Suit) := cards.filter (·.suit == s)
  let c : HandClass :=
    ⟨BySuit.ofFn fun s => (inSuit s).length, (cards.map (·.rank.hcp)).sum,
      (cards.filter (·.rank == .ace)).length, (cards.filter (·.rank == .king)).length⟩
  (c, BySuit.ofFn fun s => (inSuit s).foldl (fun b x => b ||| heldBit x.rank) 0)

/-- A call as an auction path writes it (`Call.segment`). -/
def callOfSegment (seg : String) : Option Call :=
  match seg with
  | "P" => some .pass
  | "X" => some .double
  | "XX" => some .redouble
  | _ => match seg.toList with
    | [l, t] => do
      let n := l.toNat - '0'.toNat
      let strain ← match t with
        | 'N' => some Strain.notrump
        | _ => (suitOfLetter t).map .suit
      if h : 1 ≤ n ∧ n ≤ maxLevel then some (.bid ⟨n, strain, h⟩) else none
    | _ => none

/-- One case's answer, or what is wrong with its line. -/
def answer (sys : System) (line : String) : Except String String := do
  let (auction, hand) ← match line.splitOn "\t" with
    | [a, h] => pure (a, h)
    | _ => throw s!"not an auction, a tab and a hand: {line}"
  let cards ← (hand.splitOn " " |>.filter (· ≠ "")).mapM fun t =>
    match cardOf t with
    | some c => pure c
    | none => throw s!"not a card: {t}"
  if cards.length != handSize || cards.eraseDups.length != handSize then
    throw s!"a hand is {handSize} distinct cards: {hand}"
  let (_, segs) := explainSegments (if trim auction == "-" then "" else trim auction)
  let calls ← segs.mapM fun seg => match callOfSegment seg with
    | some c => pure c
    | none => throw s!"not a call: {seg}"
  let (c, p) := classOfCards cards
  return match sys.bidAfter calls c p with
    | some x => s!"{x.call.segment} true"
    | none => "P false"

def bidSpec : Spec := { values := ["--system"] }

def cmdBid (g : Global) (a : Given) : IO UInt32 := do
  let dir ← oneSystem g (a.get? "--system")
  let (program, _) ← readSystem dir (← preludeDir)
  let (sys, _) ← liftParse (translate program)
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut code : UInt32 := 0
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let line := trim line
    if line.isEmpty then continue
    match answer sys line with
    | .ok out => stdout.putStrLn out
    | .error e =>
      IO.eprintln s!"bidc: error: {e}"
      code := 1
  stdout.flush
  return code

end Bid.Cli
