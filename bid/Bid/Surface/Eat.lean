import Bid.Surface.Syntax

/-!
A parser over a list of tokens that only eats them: from tokens `ts` it gives a
value and what is left of `ts`, never longer than `ts` (`Rest ts`). A parser
that calls itself on what another left is measured by the tokens left, so Lean
sees it stop.
-/

namespace Bid.Surface

/-- What is left of tokens `ts`: no longer than `ts`. -/
abbrev Rest {τ : Type} (ts : List τ) := {r : List τ // r.length ≤ ts.length}

/-- A parser over tokens `τ` giving an `α`. -/
def Eat (τ α : Type) : Type := (ts : List τ) → Parse (α × Rest ts)

namespace Eat

variable {τ : Type}

instance : Monad (Eat τ) where
  pure a ts := .ok (a, ⟨ts, Nat.le_refl _⟩)
  bind x f ts := match x ts with
    | .error e => .error e
    | .ok (a, ⟨r, h⟩) => match f a r with
      | .error e => .error e
      | .ok (b, ⟨r', h'⟩) => .ok (b, ⟨r', Nat.le_trans h' h⟩)

instance : MonadLift Parse (Eat τ) where
  monadLift e ts := e.map fun a => (a, ⟨ts, Nat.le_refl _⟩)

/-- The next token, left in place. -/
def peek : Eat τ (Option τ) := fun ts => .ok (ts.head?, ⟨ts, Nat.le_refl _⟩)

/-- The token after the next, left in place. -/
def peek2 : Eat τ (Option τ) := fun ts => .ok ((ts.drop 1).head?, ⟨ts, Nat.le_refl _⟩)

/-- The next token, taken; `ended` at `loc` where there is none. -/
def take (loc : Loc) (ended : String) : Eat τ τ
  | t :: rest => .ok (t, ⟨rest, by simp⟩)
  | [] => fail loc ended

/-- Whether the next token is `t`, taken if it is. -/
def eat [BEq τ] (t : τ) : Eat τ Bool
  | u :: rest => if u == t then .ok (true, ⟨rest, by simp⟩) else .ok (false, ⟨u :: rest, Nat.le_refl _⟩)
  | [] => .ok (false, ⟨[], Nat.le_refl _⟩)

/-- What a parse gave, without the proof that the tokens left are no more. -/
def strip {α : Type} {ts : List τ} : Parse (α × Rest ts) → Parse (α × List τ)
  | .ok (a, r) => .ok (a, r.1)
  | .error e => .error e

@[simp] theorem pure_apply {α : Type} (a : α) (ts : List τ) :
    (pure a : Eat τ α) ts = .ok (a, ⟨ts, Nat.le_refl _⟩) := rfl

@[simp] theorem bind_apply {α β : Type} (x : Eat τ α) (f : α → Eat τ β) (ts : List τ) :
    (x >>= f) ts = match x ts with
      | .error e => .error e
      | .ok (a, ⟨r, h⟩) => match f a r with
        | .error e => .error e
        | .ok (b, ⟨r', h'⟩) => .ok (b, ⟨r', Nat.le_trans h' h⟩) := rfl

@[simp] theorem lift_apply {α : Type} (e : Parse α) (ts : List τ) :
    (monadLift e : Eat τ α) ts = e.map fun a => (a, ⟨ts, Nat.le_refl _⟩) := rfl

@[simp] theorem peek_apply (ts : List τ) : (peek : Eat τ (Option τ)) ts = .ok (ts.head?, ⟨ts, Nat.le_refl _⟩) := rfl

@[simp] theorem peek2_apply (ts : List τ) :
    (peek2 : Eat τ (Option τ)) ts = .ok ((ts.drop 1).head?, ⟨ts, Nat.le_refl _⟩) := rfl

@[simp] theorem take_cons (loc : Loc) (ended : String) (t : τ) (rest : List τ) :
    take loc ended (t :: rest) = .ok (t, ⟨rest, by simp⟩) := rfl

theorem eat_cons [BEq τ] (t u : τ) (rest : List τ) :
    eat t (u :: rest) = if u == t then .ok (true, ⟨rest, by simp⟩) else .ok (false, ⟨u :: rest, Nat.le_refl _⟩) := rfl

@[simp] theorem eat_nil [BEq τ] (t : τ) : eat t ([] : List τ) = .ok (false, ⟨[], Nat.le_refl _⟩) := rfl

/-- A parse whose stripped result is known is that result, with some proof. -/
theorem of_strip {α : Type} {ts : List τ} {e : Parse (α × Rest ts)} {a : α} {r : List τ}
    (h : strip e = .ok (a, r)) : ∃ hr, e = .ok (a, ⟨r, hr⟩) := by
  rcases e with _ | ⟨a', r', hr'⟩
  · simp [strip] at h
  · simp only [strip, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hr', rfl⟩

end Eat

end Bid.Surface
