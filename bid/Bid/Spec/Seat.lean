/-!
Seats and sides. Seats go round the table clockwise, North, East, South, West;
North and South are one side, East and West the other.
-/

namespace Bid

inductive Seat where
  | north | east | south | west
  deriving DecidableEq, Repr, Inhabited, Hashable

inductive Side where
  | northSouth | eastWest
  deriving DecidableEq, Repr, Inhabited, Hashable

namespace Seat

def all : List Seat := [north, east, south, west]

def order : Seat → Nat
  | north => 0 | east => 1 | south => 2 | west => 3

def ofOrder (n : Nat) : Seat :=
  match n % 4 with
  | 0 => north | 1 => east | 2 => south | _ => west

/-- The seat `n` places to the left. -/
def after (s : Seat) (n : Nat) : Seat := ofOrder (s.order + n)

def partner (s : Seat) : Seat := s.after 2
def lho (s : Seat) : Seat := s.after 1
def rho (s : Seat) : Seat := s.after 3

def side : Seat → Side
  | north | south => .northSouth
  | east | west => .eastWest

theorem partner_partner (s : Seat) : s.partner.partner = s := by cases s <;> rfl

theorem side_partner (s : Seat) : s.partner.side = s.side := by cases s <;> rfl

theorem after_four (s : Seat) : s.after 4 = s := by cases s <;> rfl

theorem order_ofOrder (m : Nat) : (ofOrder m).order = m % 4 := by
  have : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases this with h | h | h | h <;> simp [ofOrder, h, order]

theorem ofOrder_mod (m : Nat) : ofOrder (m % 4) = ofOrder m := by
  simp [ofOrder]

theorem lho_after (s : Seat) (n : Nat) : (s.after n).lho = s.after (n + 1) := by
  simp only [lho, after, order_ofOrder]
  rw [← ofOrder_mod ((s.order + n) % 4 + 1), ← ofOrder_mod (s.order + (n + 1))]
  congr 1
  omega

end Seat

namespace Side

def other : Side → Side
  | northSouth => eastWest
  | eastWest => northSouth

theorem other_other (s : Side) : s.other.other = s := by cases s <;> rfl

theorem lho_side (s : Seat) : s.lho.side = s.side.other := by cases s <;> rfl

end Side

end Bid

namespace Bid

/-- One value for each seat. -/
structure BySeat (α : Type) where
  north : α
  east : α
  south : α
  west : α
  deriving DecidableEq, Repr, Hashable

namespace BySeat

variable {α : Type}

def all (a : α) : BySeat α := ⟨a, a, a, a⟩

def get (b : BySeat α) : Seat → α
  | .north => b.north | .east => b.east | .south => b.south | .west => b.west

def set (b : BySeat α) : Seat → α → BySeat α
  | .north, a => { b with north := a }
  | .east, a => { b with east := a }
  | .south, a => { b with south := a }
  | .west, a => { b with west := a }

def modify (b : BySeat α) (s : Seat) (f : α → α) : BySeat α := b.set s (f (b.get s))

@[simp] theorem get_set_self (b : BySeat α) (s : Seat) (a : α) : (b.set s a).get s = a := by
  cases s <;> rfl

@[simp] theorem get_set_other (b : BySeat α) {s t : Seat} (a : α) (h : t ≠ s) :
    (b.set s a).get t = b.get t := by
  cases s <;> cases t <;> first | rfl | exact absurd rfl h

end BySeat

/-- One value for each side. -/
structure BySide (α : Type) where
  northSouth : α
  eastWest : α
  deriving DecidableEq, Repr, Hashable

namespace BySide

variable {α : Type}

def all (a : α) : BySide α := ⟨a, a⟩

def get (b : BySide α) : Side → α
  | .northSouth => b.northSouth | .eastWest => b.eastWest

def set (b : BySide α) : Side → α → BySide α
  | .northSouth, a => { b with northSouth := a }
  | .eastWest, a => { b with eastWest := a }

def modify (b : BySide α) (s : Side) (f : α → α) : BySide α := b.set s (f (b.get s))

@[simp] theorem get_set_self (b : BySide α) (s : Side) (a : α) : (b.set s a).get s = a := by
  cases s <;> rfl

@[simp] theorem get_set_other (b : BySide α) {s t : Side} (a : α) (h : t ≠ s) :
    (b.set s a).get t = b.get t := by
  cases s <;> cases t <;> first | rfl | exact absurd rfl h

end BySide

end Bid
