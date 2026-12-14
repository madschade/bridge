import Bid.Cli.Choose

/-!
The bidder as a library other languages call through C (`lib/bidlib.c`).

In: a system's folder and the prelude's, then cases, each an auction, a tab
and a hand as `bidc bid` reads them. Out: the call for each case, as `bidc bid`
answers it (`1S true`, `P false`), or `error: …`.
-/

namespace BidLib

open Bid Bid.Cli Bid.Surface Bid.Build

initialize opened : IO.Ref (Array System) ← IO.mkRef #[]

/-- Opens the system in `dir` on the prelude in `prelude`: its handle as a
number, or `error: …`. -/
@[export bid_lib_open]
def openSystem (dir prelude : String) : IO String := do
  try
    let (program, _) ← readSystem dir prelude
    let (sys, _) ← liftParse (translate program)
    let n ← opened.modifyGet fun a => (a.size, a.push sys)
    return toString n
  catch e => return s!"error: {e}"

/-- The call the system opened as `handle` makes in the case `line`. -/
@[export bid_lib_bid]
def bid (handle : UInt32) (line : String) : IO String := do
  let some sys := (← opened.get)[handle.toNat]? | return s!"error: no system opened as {handle}"
  match answer sys line with
  | .ok out => return out
  | .error e => return s!"error: {e}"

end BidLib
