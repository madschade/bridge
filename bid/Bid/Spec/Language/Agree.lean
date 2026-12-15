import Bid.Spec.Language.State

/-!
The state agrees with `Spec`'s auction. Replaying calls from the start, with
any effects, gives the auction's seat to call, standing bid, doubling, passes
and length, so the state's `finished` and `legal` are the auction's.
-/

namespace Bid

namespace State

/-- The state after `calls`, each with its effects, from the start. -/
def replay (dealer : Seat) (calls : List (Call × Effects)) : State :=
  calls.foldl (fun s (c, e) => s.step c e) (start dealer)

/-- The auction those calls make. -/
def auctionOf (dealer : Seat) (calls : List (Call × Effects)) : Auction :=
  ⟨dealer, calls.map (·.1)⟩

theorem replay_snoc (dealer : Seat) (l : List (Call × Effects)) (c : Call) (e : Effects) :
    replay dealer (l ++ [(c, e)]) = (replay dealer l).step c e := by
  simp [replay, List.foldl_append]

theorem auctionOf_snoc (dealer : Seat) (l : List (Call × Effects)) (c : Call) (e : Effects) :
    auctionOf dealer (l ++ [(c, e)]) = (auctionOf dealer l).then c := by
  simp [auctionOf, Auction.then]

/-- What the state keeps of the auction is the auction's. -/
structure Agrees (s : State) (a : Auction) : Prop where
  seat : s.seat = a.seat
  standing : s.standing = a.lastBid
  doubled : s.doubled = a.doubled
  trailingPasses : s.trailingPasses = a.trailingPasses
  depth : s.depth = a.calls.length
  anyBid : s.standing.isSome = a.calls.any Call.isBid
  leading : s.leadingPasses = 0

theorem agrees_replay (dealer : Seat) (l : List (Call × Effects)) :
    Agrees (replay dealer l) (auctionOf dealer l) := by
  rw [← List.reverse_reverse l]
  generalize l.reverse = r
  induction r with
  | nil =>
    exact ⟨by simp [replay, start, auctionOf, Auction.seat, Auction.seatOf, Seat.after,
        Seat.ofOrder]; cases dealer <;> rfl,
      by simp [replay, start, auctionOf, Auction.lastBid, Auction.indexed],
      by simp [replay, start, auctionOf, Auction.doubled],
      by simp [replay, start, auctionOf, Auction.trailingPasses],
      by simp [replay, start, auctionOf],
      by simp [replay, start, auctionOf],
      by simp [replay, start]⟩
  | cons x r ih =>
    obtain ⟨c, e⟩ := x
    rw [List.reverse_cons, replay_snoc, auctionOf_snoc]
    obtain ⟨hseat, hstand, hdbl, htp, hdepth, hany, hlead⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Auction.seat_then, ← hseat]; rfl
    · rw [Auction.lastBid_then, ← hseat, ← hstand]; cases c <;> rfl
    · rw [Auction.doubled_then, ← hdbl]; cases c <;> rfl
    · rw [Auction.trailingPasses_then, ← htp]; rfl
    · simp [step, hdepth, Auction.then]
    · rw [Auction.anyBid_then, ← hany]
      cases c <;> simp [step, Call.isBid]
    · simp [step, hlead]

theorem finished_agrees {s : State} {a : Auction} (h : Agrees s a) : s.finished = a.finished := by
  simp only [finished, Auction.finished, h.trailingPasses, h.depth, ← h.anyBid, h.leading]
  simp

theorem legal_agrees {s : State} {a : Auction} (h : Agrees s a) (c : Call) :
    s.legal c = a.legal c := by
  simp only [legal, Auction.legal, finished_agrees h, h.standing, h.seat, h.doubled]
  cases a.lastBid with
  | none => cases c <;> rfl
  | some p => obtain ⟨t, by_⟩ := p; cases c <;> rfl

/-- After any calls, with any effects, the state's legal calls are the auction's. -/
theorem legal_replay (dealer : Seat) (l : List (Call × Effects)) (c : Call) :
    (replay dealer l).legal c = (auctionOf dealer l).legal c :=
  legal_agrees (agrees_replay dealer l) c

end State

end Bid
