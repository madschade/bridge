import Bid.Spec.Bridge.Auction

/-!
Forces: the obligation a side's last call leaves its partner under, and how it
carries from call to call. `Force.carry` is the force a call leaves its own
side under; `Force.overBid` is what an opponent's bid leaves of it.

A game force lasts until game is bid, through calls that state a weaker force
of their own. A one-round force ends at game, and an invitation at the game
level of its strain invites nothing.
-/

namespace Bid

inductive Force where
  | none
  | invitational
  | forcing
  | gameForcing
  | signoff
  | asking
  deriving DecidableEq, Repr, Inhabited, Hashable

namespace Call

/-- A bid at or above game in its strain. -/
def reachesGame : Call → Bool
  | .bid b => b.reachesGame
  | _ => false

/-- A bid exactly at the game level of its strain: 3NT, 4 of a major, 5 of a minor. -/
def atGameLevel : Call → Bool
  | .bid b => b.level == b.strain.gameLevel
  | _ => false

end Call

namespace Force

/-- A force no weaker call releases: none, an invitation, or a one-round force. -/
def yieldsToGameForce : Force → Bool
  | none | invitational | forcing => true
  | _ => false

/-- The force a call leaves its own side under. `standing` is the side's force
before the call; `stated` is the force the call's rule states; `asks` is whether
the call asks a question, which states its own obligation. -/
def carry (standing : Force) (call : Call) (stated : Force) (asks : Bool) : Force :=
  let f :=
    if standing == gameForcing && !call.reachesGame && !asks && stated.yieldsToGameForce then
      gameForcing
    else stated
  if f == gameForcing && call.reachesGame then none
  else if f == forcing && !asks && call.reachesGame then none
  else if f == invitational && call.atGameLevel then none
  else f

/-- What an opponent's bid leaves of a side's force: a game force stands, any
other ends. -/
def overBid : Force → Force
  | gameForcing => gameForcing
  | _ => none

theorem carry_keeps_game_force {call : Call} {stated : Force} {asks : Bool}
    (below : call.reachesGame = false) (noAsk : asks = false)
    (weaker : stated.yieldsToGameForce = true) :
    carry gameForcing call stated asks = gameForcing := by
  cases stated <;> simp_all [carry, yieldsToGameForce, Call.atGameLevel] <;>
    cases call <;> simp_all [Call.reachesGame, Call.atGameLevel]

theorem carry_game_ends_game_force {standing stated : Force} {call : Call} {asks : Bool}
    (game : call.reachesGame = true) : carry standing call stated asks ≠ gameForcing := by
  cases standing <;> cases stated <;> cases asks <;> simp_all [carry, yieldsToGameForce] <;>
    split <;> simp_all

theorem carry_game_ends_one_round {standing : Force} {call : Call}
    (game : call.reachesGame = true) : carry standing call forcing false ≠ forcing := by
  cases standing <;> simp_all [carry, yieldsToGameForce] <;> split <;> simp_all

theorem overBid_game_force : overBid gameForcing = gameForcing := rfl

theorem overBid_other {f : Force} (h : f ≠ gameForcing) : overBid f = none := by
  cases f <;> simp_all [overBid]

end Force

end Bid
