import Bid.Build.GraphLemmas
import Bid.Spec.Checked

/-!
# A passing check, in the spec's terms

In: a system, and expansions each of a position in the slot asked for
(`FetchOk`), as the pool gives. Out: `CheckSound`, the statement that a walk
reporting no error has the properties of `Bid/Spec/Checked.lean`: every hand
gets a call wherever a `cover` set applies (`Spec.Covers`), and no hand fits
two offers neither beats (`Spec.Unambiguous`).
-/

namespace Bid.Build

/-- A walk that reports no error is of a system that covers and is
unambiguous. -/
def CheckSound : Prop :=
  ∀ (sys : System) (f : Pos → Id Expansion), sys.noNames = true → FetchOk f sys →
    (∀ d ∈ (walkWith f sys).graph.diagnostics, d.level ≠ .error) →
    Spec.Covers sys ∧ Spec.Unambiguous sys

end Bid.Build
