import Bid.Spec.Bridge.Call
import Bid.Spec.Bridge.Seat

/-!
Auctions: a dealer and the calls made so far. What the auction stands at (the
last bid and who made it, whether it is doubled), which calls are legal next,
and when it is over.

`calls[i]` was made by `dealer.after i`.
-/

namespace Bid

inductive Doubled where
  | undoubled | doubled | redoubled
  deriving DecidableEq, Repr, Inhabited, Hashable

structure Auction where
  dealer : Seat
  calls : List Call
  deriving DecidableEq

namespace Auction

def empty (dealer : Seat) : Auction := ⟨dealer, []⟩

def seatOf (a : Auction) (i : Nat) : Seat := a.dealer.after i

/-- The seat to call. -/
def seat (a : Auction) : Seat := a.seatOf a.calls.length

def «then» (a : Auction) (c : Call) : Auction := ⟨a.dealer, a.calls ++ [c]⟩

/-- Each call with the index it was made at. -/
def indexed (a : Auction) : List (Nat × Call) :=
  a.calls.zipIdx.map fun (c, i) => (i, c)

/-- The standing bid and the seat that made it. -/
def lastBid (a : Auction) : Option (Bid × Seat) :=
  a.indexed.foldl (init := none) fun acc (i, c) =>
    match c with
    | .bid b => some (b, a.seatOf i)
    | _ => acc

/-- Whether the standing bid is doubled or redoubled. -/
def doubled (a : Auction) : Doubled :=
  a.calls.foldl (init := .undoubled) fun d c =>
    match c with
    | .bid _ => .undoubled
    | .double => .doubled
    | .redouble => .redoubled
    | .pass => d

/-- Passes since the last call that was not one. -/
def trailingPasses (a : Auction) : Nat :=
  (a.calls.reverse.takeWhile (· == .pass)).length

/-- Three passes after a bid, or four passes from the start. -/
def finished (a : Auction) : Bool :=
  (a.trailingPasses ≥ 3 && a.calls.any Call.isBid) ||
    (a.calls.length == 4 && a.trailingPasses == 4)

def legal (a : Auction) (c : Call) : Bool :=
  !a.finished &&
    match c, a.lastBid with
    | .pass, _ => true
    | .bid _, none => true
    | .bid b, some (s, _) => b.rank > s.rank
    | _, none => false
    | .double, some (_, by_) => by_.side != a.seat.side && a.doubled == .undoubled
    | .redouble, some (_, by_) => by_.side == a.seat.side && a.doubled == .doubled

/-- Every legal call: pass, double, redouble, then bids lowest first. -/
def legalCalls (a : Auction) : List Call :=
  ([Call.pass, .double, .redouble] ++ Bid.all.map Call.bid).filter a.legal

theorem calls_then (a : Auction) (c : Call) : (a.then c).calls = a.calls ++ [c] := rfl

theorem seat_then (a : Auction) (c : Call) : (a.then c).seat = a.seat.lho := by
  simp only [seat, seatOf, calls_then, List.length_append, List.length_singleton]
  exact (Seat.lho_after a.dealer a.calls.length).symm

theorem lastBid_then (a : Auction) (c : Call) :
    (a.then c).lastBid = match c with
      | .bid b => some (b, a.seat)
      | _ => a.lastBid := by
  simp only [lastBid, indexed, calls_then, List.zipIdx_append, List.map_append, List.foldl_append,
    List.zipIdx_singleton, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, seat,
    seatOf, Nat.zero_add]
  cases c <;> rfl

theorem doubled_then (a : Auction) (c : Call) :
    (a.then c).doubled = match c with
      | .bid _ => .undoubled
      | .double => .doubled
      | .redouble => .redoubled
      | .pass => a.doubled := by
  cases c <;> simp [doubled, calls_then, List.foldl_append]

theorem trailingPasses_then (a : Auction) (c : Call) :
    (a.then c).trailingPasses = if c.acts then 0 else a.trailingPasses + 1 := by
  simp only [trailingPasses, calls_then, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.takeWhile_cons]
  cases c <;> simp [Call.acts]

theorem anyBid_then (a : Auction) (c : Call) :
    (a.then c).calls.any Call.isBid = (c.isBid || a.calls.any Call.isBid) := by
  simp [calls_then, Bool.or_comm]

theorem pass_legal (a : Auction) (h : a.finished = false) : a.legal .pass = true := by
  simp [legal, h]

end Auction

end Bid
