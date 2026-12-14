import Std.Data.HashMap

/-!
# Shards

In: keys and how to work out each one's value. Out: each key's value, worked
out once, shared by every thread.

The map is spread over many maps, a key's hash picking its map, so two threads
seldom wait for the same one, and each map stays small: a map shared between
threads is never updated in place, so each change copies the map it is in.
-/

namespace Bid.Build

/-- How many maps a `Shards` is spread over: enough that each holds a few
dozen keys on the biggest systems (`sayc` queues about 750,000 positions). -/
def shardCount : Nat := 65536

structure Shards (κ α : Type) [BEq κ] [Hashable κ] where
  maps : Array (IO.Ref (Std.HashMap κ α))

namespace Shards

variable {κ α : Type} [BEq κ] [Hashable κ]

def new : IO (Shards κ α) := return ⟨← (Array.range shardCount).mapM fun _ => IO.mkRef {}⟩

/-- The map that holds `k`. -/
def map (sh : Shards κ α) (k : κ) : IO (IO.Ref (Std.HashMap κ α)) :=
  match sh.maps[(hash k).toNat % sh.maps.size]? with
  | some m => pure m
  | none => throw (IO.userError "no maps")

/-- The value at `k`, and whether this call put it there: `make ()` if no
value was there. `make` runs while the map is held, so it should be quick. -/
def getOrPut (sh : Shards κ α) (k : κ) (make : Unit → α) : IO (α × Bool) := do
  (← sh.map k).modifyGet fun m => match m[k]? with
    | some v => ((v, false), m)
    | none => let v := make (); ((v, true), m.insert k v)

def set (sh : Shards κ α) (k : κ) (v : α) : IO Unit := do (← sh.map k).modify (·.insert k v)

/-- `f` of the value at `k`, if any: the value it gives put at `k`, and the
answer returned, while the map is held. -/
def update {β : Type} (sh : Shards κ α) (k : κ) (f : Option α → α × β) : IO β := do
  (← sh.map k).modifyGet fun m => let (v, b) := f m[k]?; (b, m.insert k v)

end Shards

end Bid.Build
