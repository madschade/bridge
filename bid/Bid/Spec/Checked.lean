import Bid.Spec.System

/-!
# What a passing check promises

In: a system. Out: the properties `bidc check` decides, stated from the
definitions of `Spec` alone: which states the system's auctions reach
(`Reaches`), that a hand gets a call wherever a `cover` set applies
(`Covers`), and that no hand fits two offers neither beats (`Unambiguous`).
`Bid/Build/Sound.lean` states that a walk reporting no error has them.

What `Covers` leaves out, as the check does: a state where no situation
applies (a gap), where the auction is over, or past the system's depth, has no
tiers, so no `cover` set; nothing is claimed there, nor at the states after it,
which `Reaches` does not go on to. A set without `cover` claims nothing. At a
state with a catch-all every hand gets a call. A hand outside the hands the
catch-all is confined to (`Offers.domain`) is not claimed.
-/

namespace Bid.Spec

open Bid Bid.System

/-- The states the system's auctions reach from North's deal: the start, and
the state after a call some hand the seat to call can be dealt makes. A pass
before anyone opened is left out, as `replay` leaves it out. -/
inductive Reaches (sys : System) : State → Prop
  | start : Reaches sys (State.start .north)
  | step {s : State} {c : Call} : Reaches sys s → (s.standing.isSome = true ∨ c ≠ .pass) →
      (∃ i, dealable s i = true ∧ (shows sys s c).testBit i = true) → Reaches sys (advance sys s c)

/-- Wherever a situation marked `cover` applies, every hand the seat to call
can be dealt, within the hands the catch-all is confined to, gets a call. -/
def Covers (sys : System) : Prop :=
  ∀ s, Reaches sys s → (sys.tiers s).any (·.cover) = true →
    ∀ (h : Hand) (i : Nat), HandClass.all[i]? = some h.toClass → dealable s i = true →
      (offers sys s).domain.holds h.toClass = true →
      (pickAny (offers sys s) h.toClass (placement h)).isSome = true

/-- No hand the seat to call can be dealt fits two offers of one tier and one
priority with different calls: the call a hand makes never rests on the order
the rules are written in. -/
def Unambiguous (sys : System) : Prop :=
  ∀ s, Reaches sys s → ∀ a ∈ (offers sys s).offers, ∀ b ∈ (offers sys s).offers,
    a.tier = b.tier → a.rule.priority = b.rule.priority →
    ∀ (h : Hand) (i : Nat), HandClass.all[i]? = some h.toClass → dealable s i = true →
      a.needs.holdsAt h.toClass (placement h) = true → b.needs.holdsAt h.toClass (placement h) = true →
      a.call = b.call

end Bid.Spec
