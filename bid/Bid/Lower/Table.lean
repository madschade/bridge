import Bid.Core
import Bid.Build.Json

/-!
# The decision table

In: a system. Out: the system as JSON (`System.table`), every situation and
rule as data, for a runtime in another language to bid by; and the reader that
turns it back into the system (`System.ofTable`), proved to give back the
system it was written from (`System.ofTable_table`).

A structure is an object, its fields in order; a type with several
constructors is a string for one with no arguments (`"hcp"`) and an array of
its name and arguments otherwise (`["length", "H"]`); an option is `null` or
its value; a list or pair an array. A rule's needs and why they cannot be
read depend on the suit its side has agreed: each is an object with an entry
for no suit and for each suit (`"none"`, `"C"`, `"D"`, `"H"`, `"S"`).

The proof is about the JSON value, not its text: `Json.render` writes it, and
a runtime's JSON parser reads it.
-/

namespace Bid.Lower

open Bid Bid.Build

/-- A type written as JSON and read back: reading gives back what was
written. -/
class Coded (α : Type) where
  enc : α → Json
  dec : Json → Option α
  dec_enc : ∀ a, dec (enc a) = some a

export Coded (enc dec dec_enc)

attribute [simp] Coded.dec_enc

/-- Two values written alike are alike. -/
theorem Coded.enc_inj {α : Type} [Coded α] {a b : α} (h : enc a = enc b) : a = b := by
  have := dec_enc a
  rw [h, dec_enc] at this
  exact (Option.some_inj.mp this).symm

/-- A coded type none of whose values is written as `null`, which an option
keeps for none. -/
class NotNull (α : Type) [Coded α] : Prop where
  enc_ne_null : ∀ a : α, enc a ≠ .null

instance : Coded Bool where
  enc := .bool
  dec | .bool b => some b | _ => none
  dec_enc _ := rfl

instance : NotNull Bool := ⟨fun _ => nofun⟩

instance : Coded String where
  enc := .str
  dec | .str s => some s | _ => none
  dec_enc _ := rfl

instance : NotNull String := ⟨fun _ => nofun⟩

instance : Coded Int where
  enc := .int
  dec | .int i => some i | _ => none
  dec_enc _ := rfl

instance : NotNull Int := ⟨fun _ => nofun⟩

instance : Coded Nat where
  enc n := .int n
  dec | .int i => if 0 ≤ i then some i.toNat else none | _ => none
  dec_enc n := by simp

instance : NotNull Nat := ⟨fun _ => nofun⟩

instance {α : Type} [Coded α] [NotNull α] : Coded (Option α) where
  enc | none => .null | some a => enc a
  dec | .null => some none | j => (dec j).map some
  dec_enc
    | none => rfl
    | some a => by
      show (match enc a with | .null => some none | j => (dec j).map some) = some (some a)
      split
      · rename_i h; exact absurd h (NotNull.enc_ne_null a)
      · simp

instance {α : Type} [Coded α] : Coded (List α) where
  enc xs := .arr (xs.map enc)
  dec | .arr js => js.mapM dec | _ => none
  dec_enc xs := by
    show (xs.map enc).mapM dec = some xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [List.mapM_cons, ih]

instance {α : Type} [Coded α] : NotNull (List α) := ⟨fun _ => nofun⟩

instance {α β : Type} [Coded α] [Coded β] : Coded (α × β) where
  enc | (a, b) => .arr [enc a, enc b]
  dec | .arr [a, b] => do pure (← dec a, ← dec b) | _ => none
  dec_enc | (a, b) => by simp

instance {α β : Type} [Coded α] [Coded β] : NotNull (α × β) := ⟨fun (_, _) => nofun⟩

/-- A type with finitely many values, each written as its name. -/
@[reducible] def Coded.ofNames {α : Type} (name : α → String) (read : String → Option α)
    (h : ∀ a, read (name a) = some a) : Coded α where
  enc a := .str (name a)
  dec | .str s => read s | _ => none
  dec_enc a := h a

instance : Coded Suit := Coded.ofNames
  (fun | .clubs => "C" | .diamonds => "D" | .hearts => "H" | .spades => "S")
  (fun | "C" => some .clubs | "D" => some .diamonds | "H" => some .hearts | "S" => some .spades | _ => none)
  (by intro a; cases a <;> rfl)

instance : NotNull Suit := ⟨fun _ => nofun⟩

instance : Coded Strain where
  enc | .suit t => enc t | .notrump => .str "N"
  dec | .str "N" => some .notrump | j => (dec j).map .suit
  dec_enc a := by cases a with
    | notrump => rfl
    | suit t => cases t <;> rfl

instance : Coded Seat := Coded.ofNames
  (fun | .north => "N" | .east => "E" | .south => "S" | .west => "W")
  (fun | "N" => some .north | "E" => some .east | "S" => some .south | "W" => some .west | _ => none)
  (by intro a; cases a <;> rfl)

instance : Coded Doubled := Coded.ofNames
  (fun | .undoubled => "undoubled" | .doubled => "doubled" | .redoubled => "redoubled")
  (fun | "undoubled" => some .undoubled | "doubled" => some .doubled | "redoubled" => some .redoubled
       | _ => none)
  (by intro a; cases a <;> rfl)

instance : Coded Force := Coded.ofNames
  (fun | .none => "none" | .invitational => "invitational" | .forcing => "forcing"
       | .gameForcing => "gameForcing" | .signoff => "signoff" | .asking => "asking")
  (fun | "none" => some .none | "invitational" => some .invitational | "forcing" => some .forcing
       | "gameForcing" => some .gameForcing | "signoff" => some .signoff | "asking" => some .asking
       | _ => none)
  (by intro a; cases a <;> rfl)

instance : Coded Who := Coded.ofNames
  (fun | .me => "me" | .partner => "partner" | .lho => "lho" | .rho => "rho")
  (fun | "me" => some .me | "partner" => some .partner | "lho" => some .lho | "rho" => some .rho
       | _ => none)
  (by intro a; cases a <;> rfl)

instance : Coded Team := Coded.ofNames
  (fun | .us => "us" | .them => "them")
  (fun | "us" => some .us | "them" => some .them | _ => none)
  (by intro a; cases a <;> rfl)

instance : Coded SeatField := Coded.ofNames
  (fun | .calls => "calls" | .acted => "acted" | .lastCall => "lastCall" | .lastBid => "lastBid"
       | .sinceOpening => "sinceOpening" | .sincePartnerEntered => "sincePartnerEntered"
       | .competed => "competed" | .partnerActedSince => "partnerActedSince"
       | .partnerBidSince => "partnerBidSince" | .partnerBidSinceCall => "partnerBidSinceCall"
       | .ranFromDouble => "ranFromDouble" | .range => "range")
  (fun | "calls" => some .calls | "acted" => some .acted | "lastCall" => some .lastCall
       | "lastBid" => some .lastBid | "sinceOpening" => some .sinceOpening
       | "sincePartnerEntered" => some .sincePartnerEntered | "competed" => some .competed
       | "partnerActedSince" => some .partnerActedSince | "partnerBidSince" => some .partnerBidSince
       | "partnerBidSinceCall" => some .partnerBidSinceCall | "ranFromDouble" => some .ranFromDouble
       | "range" => some .range | _ => none)
  (by intro a; cases a <;> rfl)

instance : Coded SideField := Coded.ofNames
  (fun | .fit => "fit" | .suits => "suits" | .force => "force" | .asking => "asking"
       | .lastBid => "lastBid" | .firstActor => "firstActor" | .acted => "acted")
  (fun | "fit" => some .fit | "suits" => some .suits | "force" => some .force | "asking" => some .asking
       | "lastBid" => some .lastBid | "firstActor" => some .firstActor | "acted" => some .acted
       | _ => none)
  (by intro a; cases a <;> rfl)

instance : Coded Part := Coded.ofNames
  (fun | .strain => "strain" | .level => "level" | .gameLevel => "gameLevel" | .tag => "tag"
       | .count => "count" | .last => "last")
  (fun | "strain" => some .strain | "level" => some .level | "gameLevel" => some .gameLevel
       | "tag" => some .tag | "count" => some .count | "last" => some .last | _ => none)
  (by intro a; cases a <;> rfl)

instance : Coded Cmp := Coded.ofNames
  (fun | .eq => "=" | .ne => "!=" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">=")
  (fun | "=" => some .eq | "!=" => some .ne | "<" => some .lt | "<=" => some .le | ">" => some .gt
       | ">=" => some .ge | _ => none)
  (by intro a; cases a <;> rfl)

instance : Coded Reading := Coded.ofNames
  (fun | .least => "least" | .most => "most" | .middle => "middle")
  (fun | "least" => some .least | "most" => some .most | "middle" => some .middle | _ => none)
  (by intro a; cases a <;> rfl)

instance : Coded Bid where
  enc b := .obj [("level", enc b.level), ("strain", enc b.strain)]
  dec
    | .obj [(_, l), (_, t)] => do
      let n ← dec l
      let t ← dec t
      if h : 1 ≤ n ∧ n ≤ maxLevel then some ⟨n, t, h⟩ else none
    | _ => none
  dec_enc b := by
    obtain ⟨n, t, h⟩ := b
    simp (config := { proj := false }) [h]

instance : Coded Call where
  enc | .pass => .str "P" | .double => .str "X" | .redouble => .str "XX" | .bid b => enc b
  dec
    | .str "P" => some .pass | .str "X" => some .double | .str "XX" => some .redouble
    | j => (dec j).map .bid
  dec_enc
    | Call.pass | Call.double | Call.redouble => rfl
    | Call.bid b => by
      have h : dec (enc b) = some b := dec_enc b
      obtain ⟨kvs, hk⟩ : ∃ kvs, enc b = Json.obj kvs := ⟨_, rfl⟩
      show (match enc b with
        | .str "P" => some Call.pass | .str "X" => some Call.double | .str "XX" => some Call.redouble
        | j => (dec j).map Call.bid) = _
      rw [hk] at h ⊢
      simp only [h, Option.map_some]

instance : Coded Metric where
  enc
    | .hcp => .str "hcp" | .totalPoints => .str "totalPoints" | .ruleOf20 => .str "ruleOf20"
    | .shortness => .str "shortness" | .doubletons => .str "doubletons" | .aces => .str "aces"
    | .kings => .str "kings" | .queensJacks => .str "queensJacks"
    | .supportPoints t => .arr [.str "supportPoints", enc t]
    | .length t => .arr [.str "length", enc t]
  dec
    | .str "hcp" => some .hcp | .str "totalPoints" => some .totalPoints
    | .str "ruleOf20" => some .ruleOf20 | .str "shortness" => some .shortness
    | .str "doubletons" => some .doubletons | .str "aces" => some .aces | .str "kings" => some .kings
    | .str "queensJacks" => some .queensJacks
    | .arr [.str "supportPoints", t] => (dec t).map .supportPoints
    | .arr [.str "length", t] => (dec t).map .length
    | _ => none
  dec_enc a := by cases a <;> first | rfl | (rename_i t; cases t <;> rfl)

instance : Coded Placed where
  enc
    | .top t => .arr [.str "top", enc t]
    | .ak t => .arr [.str "ak", enc t]
    | .sideAk t => .arr [.str "sideAk", enc t]
  dec
    | .arr [.str "top", t] => (dec t).map .top
    | .arr [.str "ak", t] => (dec t).map .ak
    | .arr [.str "sideAk", t] => (dec t).map .sideAk
    | _ => none
  dec_enc a := by cases a <;> (rename_i t; cases t <;> rfl)

instance : Coded Total where
  enc
    | .length t => .arr [.str "length", enc t]
    | .hcp r => .arr [.str "hcp", enc r]
    | .sp t r => .arr [.str "sp", enc t, enc r]
    | .aces => .str "aces"
    | .kings => .str "kings"
  dec
    | .arr [.str "length", t] => (dec t).map .length
    | .arr [.str "hcp", r] => (dec r).map .hcp
    | .arr [.str "sp", t, r] => do pure (.sp (← dec t) (← dec r))
    | .str "aces" => some .aces
    | .str "kings" => some .kings
    | _ => none
  dec_enc a := by
    cases a with
    | length t => cases t <;> rfl
    | hcp r => cases r <;> rfl
    | sp t r => cases t <;> cases r <;> rfl
    | aces => rfl
    | kings => rfl

instance : Coded Range where
  enc r := .obj [("min", enc r.min), ("max", enc r.max)]
  dec | .obj [(_, a), (_, b)] => do pure ⟨← dec a, ← dec b⟩ | _ => none
  dec_enc r := by simp

instance : Coded Bound where
  enc b := .obj [("metric", enc b.metric), ("range", enc b.range)]
  dec | .obj [(_, a), (_, b)] => do pure ⟨← dec a, ← dec b⟩ | _ => none
  dec_enc b := by simp

instance : Coded Longer where
  enc l := .obj [("longer", enc l.longer), ("shorter", enc l.shorter), ("orEqual", enc l.orEqual)]
  dec | .obj [(_, a), (_, b), (_, c)] => do pure ⟨← dec a, ← dec b, ← dec c⟩ | _ => none
  dec_enc l := by simp

instance : Coded Term where
  enc t := .obj [("bounds", enc t.bounds), ("longer", enc t.longer), ("placed", enc t.placed),
    ("notes", enc t.notes)]
  dec | .obj [(_, a), (_, b), (_, c), (_, d)] => do pure ⟨← dec a, ← dec b, ← dec c, ← dec d⟩ | _ => none
  dec_enc t := by simp

instance : Coded Constraint where
  enc k := enc k.terms
  dec j := (dec j).map Constraint.mk
  dec_enc k := by simp

def Needs.enc : Needs → Json
  | .plain c => .arr [.str "plain", Lower.enc c]
  | .total t r => .arr [.str "total", Lower.enc t, Lower.enc r]
  | .and a b => .arr [.str "and", Needs.enc a, Needs.enc b]
  | .or a b => .arr [.str "or", Needs.enc a, Needs.enc b]

def Needs.dec : Json → Option Needs
  | .arr [.str "plain", c] => (Lower.dec c).map .plain
  | .arr [.str "total", t, r] => do pure (.total (← Lower.dec t) (← Lower.dec r))
  | .arr [.str "and", a, b] => do pure (.and (← Needs.dec a) (← Needs.dec b))
  | .arr [.str "or", a, b] => do pure (.or (← Needs.dec a) (← Needs.dec b))
  | _ => none

instance : Coded Needs where
  enc := Needs.enc
  dec := Needs.dec
  dec_enc n := by
    induction n with
    | plain c => simp [Needs.enc, Needs.dec]
    | total t r => simp [Needs.enc, Needs.dec]
    | and a b iha ihb => simp [Needs.enc, Needs.dec, iha, ihb]
    | or a b iha ihb => simp [Needs.enc, Needs.dec, iha, ihb]

instance : NotNull Needs := ⟨fun n => by cases n <;> nofun⟩

instance : Coded CallPattern where
  enc
    | .fixed c => .arr [.str "fixed", enc c]
    | .cheapest t n => .arr [.str "cheapest", enc t, enc n]
  dec
    | .arr [.str "fixed", c] => (dec c).map .fixed
    | .arr [.str "cheapest", t, n] => do pure (.cheapest (← dec t) (← dec n))
    | _ => none
  dec_enc a := by cases a <;> simp

instance : Coded Value where
  enc
    | .nat n => .arr [.str "nat", enc n]
    | .bool b => .arr [.str "bool", enc b]
    | .seat t => .arr [.str "seat", enc t]
    | .bid b t => .arr [.str "bid", enc b, enc t]
    | .strain t => .arr [.str "strain", enc t]
    | .call c => .arr [.str "call", enc c]
    | .force f => .arr [.str "force", enc f]
    | .name n => .arr [.str "name", enc n]
    | .strains l => .arr [.str "strains", enc l]
    | .names l => .arr [.str "names", enc l]
    | .doubled d => .arr [.str "doubled", enc d]
  dec
    | .arr [.str "nat", n] => (dec n).map .nat
    | .arr [.str "bool", b] => (dec b).map .bool
    | .arr [.str "seat", t] => (dec t).map .seat
    | .arr [.str "bid", b, t] => do pure (.bid (← dec b) (← dec t))
    | .arr [.str "strain", t] => (dec t).map .strain
    | .arr [.str "call", c] => (dec c).map .call
    | .arr [.str "force", f] => (dec f).map .force
    | .arr [.str "name", n] => (dec n).map .name
    | .arr [.str "strains", l] => (dec l).map .strains
    | .arr [.str "names", l] => (dec l).map .names
    | .arr [.str "doubled", d] => (dec d).map .doubled
    | _ => none
  dec_enc a := by cases a <;> simp (config := { proj := false })

instance : Coded Field where
  enc
    | .seat w f => .arr [.str "seat", enc w, enc f]
    | .side t f => .arr [.str "side", enc t, enc f]
    | .openingSeat => .str "openingSeat" | .openingBid => .str "openingBid"
    | .standingSeat => .str "standingSeat" | .standingBid => .str "standingBid"
    | .standingLevel => .str "standingLevel" | .doubled => .str "doubled"
    | .trailingPasses => .str "trailingPasses" | .depth => .str "depth" | .flags => .str "flags"
  dec
    | .arr [.str "seat", w, f] => do pure (.seat (← dec w) (← dec f))
    | .arr [.str "side", t, f] => do pure (.side (← dec t) (← dec f))
    | .str "openingSeat" => some .openingSeat | .str "openingBid" => some .openingBid
    | .str "standingSeat" => some .standingSeat | .str "standingBid" => some .standingBid
    | .str "standingLevel" => some .standingLevel | .str "doubled" => some .doubled
    | .str "trailingPasses" => some .trailingPasses | .str "depth" => some .depth
    | .str "flags" => some .flags
    | _ => none
  dec_enc a := by cases a <;> simp (config := { proj := false })

def Expr.enc : Expr → Json
  | .field f => .arr [.str "field", Lower.enc f]
  | .part e p => .arr [.str "part", Expr.enc e, Lower.enc p]
  | .lit v => .arr [.str "lit", Lower.enc v]
  | .who w => .arr [.str "who", Lower.enc w]

def Expr.dec : Json → Option Expr
  | .arr [.str "field", f] => (Lower.dec f).map .field
  | .arr [.str "part", e, p] => do pure (.part (← Expr.dec e) (← Lower.dec p))
  | .arr [.str "lit", v] => (Lower.dec v).map .lit
  | .arr [.str "who", w] => (Lower.dec w).map .who
  | _ => none

instance : Coded Expr where
  enc := Expr.enc
  dec := Expr.dec
  dec_enc e := by
    induction e with
    | part e p ih => simp (config := { proj := false }) [Expr.enc, Expr.dec, ih]
    | _ => simp (config := { proj := false }) [Expr.enc, Expr.dec]

instance : Coded CallClass where
  enc
    | .any => .str "any"
    | .bids l t => .arr [.str "bids", enc l, enc t]
  dec
    | .str "any" => some .any
    | .arr [.str "bids", l, t] => do pure (.bids (← dec l) (← dec t))
    | _ => none
  dec_enc a := by cases a <;> simp (config := { proj := false })

instance : Coded Among where
  enc
    | .cls c => .arr [.str "cls", enc c]
    | .tag t => .arr [.str "tag", enc t]
    | .team t => .arr [.str "team", enc t]
    | .strains l => .arr [.str "strains", enc l]
    | .expr e => .arr [.str "expr", enc e]
  dec
    | .arr [.str "cls", c] => (dec c).map .cls
    | .arr [.str "tag", t] => (dec t).map .tag
    | .arr [.str "team", t] => (dec t).map .team
    | .arr [.str "strains", l] => (dec l).map .strains
    | .arr [.str "expr", e] => (dec e).map .expr
    | _ => none
  dec_enc a := by cases a <;> simp (config := { proj := false })

def Guard.enc : Guard → Json
  | .yes => .str "yes"
  | .and g h => .arr [.str "and", Guard.enc g, Guard.enc h]
  | .or g h => .arr [.str "or", Guard.enc g, Guard.enc h]
  | .not g => .arr [.str "not", Guard.enc g]
  | .holds e => .arr [.str "holds", Lower.enc e]
  | .cmp o a b => .arr [.str "cmp", Lower.enc o, Lower.enc a, Lower.enc b]
  | .mem e a => .arr [.str "mem", Lower.enc e, Lower.enc a]

def Guard.dec : Json → Option Guard
  | .str "yes" => some .yes
  | .arr [.str "and", g, h] => do pure (.and (← Guard.dec g) (← Guard.dec h))
  | .arr [.str "or", g, h] => do pure (.or (← Guard.dec g) (← Guard.dec h))
  | .arr [.str "not", g] => (Guard.dec g).map .not
  | .arr [.str "holds", e] => (Lower.dec e).map .holds
  | .arr [.str "cmp", o, a, b] => do pure (.cmp (← Lower.dec o) (← Lower.dec a) (← Lower.dec b))
  | .arr [.str "mem", e, a] => do pure (.mem (← Lower.dec e) (← Lower.dec a))
  | _ => none

instance : Coded Guard where
  enc := Guard.enc
  dec := Guard.dec
  dec_enc g := by
    induction g with
    | and g h ihg ihh => simp (config := { proj := false }) [Guard.enc, Guard.dec, ihg, ihh]
    | or g h ihg ihh => simp (config := { proj := false }) [Guard.enc, Guard.dec, ihg, ihh]
    | not g ih => simp (config := { proj := false }) [Guard.enc, Guard.dec, ih]
    | _ => simp (config := { proj := false }) [Guard.enc, Guard.dec]

/-- The suits a side may have agreed: none, or one. -/
def fits : List (Option Suit) := [none, some .clubs, some .diamonds, some .hearts, some .spades]

theorem mem_fits (x : Option Suit) : x ∈ fits := by
  rcases x with _ | t
  · simp [fits]
  · cases t <;> simp [fits]

/-- A function of the suit a side has agreed, if any: `{"any": v}` where it is
`v` whatever the suit, else its value for none and for each suit. -/
instance {β : Type} [Coded β] : Coded (Option Suit → β) where
  enc f :=
    if fits.all (fun x => decide (enc (f x) = enc (f none))) then .obj [("any", enc (f none))]
    else .obj [("none", enc (f none)), ("C", enc (f (some .clubs))), ("D", enc (f (some .diamonds))),
      ("H", enc (f (some .hearts))), ("S", enc (f (some .spades)))]
  dec
    | .obj [(_, v)] => (dec v).map fun v _ => v
    | .obj [(_, n), (_, c), (_, d), (_, h), (_, s)] => do
      let n ← dec n
      let c ← dec c
      let d ← dec d
      let h ← dec h
      let s ← dec s
      pure fun
        | none => n | some .clubs => c | some .diamonds => d | some .hearts => h | some .spades => s
    | _ => none
  dec_enc f := by
    by_cases hall : fits.all (fun x => decide (enc (f x) = enc (f none))) = true
    · simp only [hall, ite_true]
      simp (config := { proj := false }) only [Coded.dec_enc, Option.map_some]
      congr 1
      funext x
      have := List.all_eq_true.mp hall x (mem_fits x)
      exact (Coded.enc_inj (of_decide_eq_true this)).symm
    · simp only [hall, Bool.false_eq_true, ite_false]
      simp (config := { proj := false }) only [Coded.dec_enc, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def]
      congr 1
      funext x
      rcases x with _ | t
      · rfl
      · cases t <;> rfl

instance : Coded Meaning where
  enc m := .obj [("shows", enc m.shows), ("denies", enc m.denies), ("why", enc m.why),
    ("instruction", enc m.instruction), ("alias", enc m.alias), ("convention", enc m.convention)]
  dec
    | .obj [(_, a), (_, b), (_, c), (_, d), (_, e), (_, f)] => do
      pure ⟨← dec a, ← dec b, ← dec c, ← dec d, ← dec e, ← dec f⟩
    | _ => none
  dec_enc m := by simp (config := { proj := false })

instance : Coded Rule where
  enc r := .obj [("guard", enc r.guard), ("call", enc r.call), ("needs", enc r.needs),
    ("needsProblem", enc r.needsProblem), ("catchAll", enc r.catchAll), ("isElse", enc r.isElse),
    ("priority", enc r.priority), ("force", enc r.force), ("asking", enc r.asking),
    ("agree", enc r.agree), ("sets", enc r.sets), ("tag", enc r.tag), ("meaning", enc r.meaning),
    ("loc", enc r.loc), ("needsText", enc r.needsText)]
  dec
    | .obj [(_, a), (_, b), (_, c), (_, d), (_, e), (_, f), (_, g), (_, h), (_, i), (_, j), (_, k),
        (_, l), (_, m), (_, n), (_, o)] => do
      pure ⟨← dec a, ← dec b, ← dec c, ← dec d, ← dec e, ← dec f, ← dec g, ← dec h, ← dec i,
        ← dec j, ← dec k, ← dec l, ← dec m, ← dec n, ← dec o⟩
    | _ => none
  dec_enc r := by simp (config := { proj := false })

instance : Coded Situation where
  enc x := .obj [("source", enc x.source), ("kind", enc x.kind), ("guardText", enc x.guardText),
    ("name", enc x.name), ("domainText", enc x.domainText), ("trumpText", enc x.trumpText),
    ("guard", enc x.guard), ("specificity", enc x.specificity), ("fallback", enc x.fallback),
    ("isPartial", enc x.isPartial), ("cover", enc x.cover), ("domain", enc x.domain),
    ("rules", enc x.rules)]
  dec
    | .obj [(_, a), (_, b), (_, c), (_, d), (_, e), (_, f), (_, g), (_, h), (_, i), (_, j), (_, k),
        (_, l), (_, m)] => do
      pure ⟨← dec a, ← dec b, ← dec c, ← dec d, ← dec e, ← dec f, ← dec g, ← dec h, ← dec i,
        ← dec j, ← dec k, ← dec l, ← dec m⟩
    | _ => none
  dec_enc x := by simp (config := { proj := false })

/-- A situation with each rule written as its place in a pool (`idx`). -/
def Situation.encWith (idx : Rule → Nat) (x : Situation) : Json :=
  .obj [("source", enc x.source), ("kind", enc x.kind), ("guardText", enc x.guardText),
    ("name", enc x.name), ("domainText", enc x.domainText), ("trumpText", enc x.trumpText),
    ("guard", enc x.guard), ("specificity", enc x.specificity), ("fallback", enc x.fallback),
    ("isPartial", enc x.isPartial), ("cover", enc x.cover), ("domain", enc x.domain),
    ("rules", enc (x.rules.map idx))]

/-- A situation written by `encWith`, each rule read from its place by `look`. -/
def Situation.decWith (look : Nat → Option Rule) : Json → Option Situation
  | .obj [(_, a), (_, b), (_, c), (_, d), (_, e), (_, f), (_, g), (_, h), (_, i), (_, j), (_, k),
      (_, l), (_, m)] => do
    let places : List Nat ← dec m
    pure ⟨← dec a, ← dec b, ← dec c, ← dec d, ← dec e, ← dec f, ← dec g, ← dec h, ← dec i,
      ← dec j, ← dec k, ← dec l, ← places.mapM look⟩
  | _ => none

/-- A list each of whose items `f` reads back from `g` is read back whole. -/
theorem mapM_map_self {α β : Type} {f : β → Option α} {g : α → β} {l : List α}
    (h : ∀ x ∈ l, f (g x) = some x) : (l.map g).mapM f = some l := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, List.mapM_cons, h y (by simp), ih (fun x hx => h x (by simp [hx]))]
    rfl

theorem mapM_look {look : Nat → Option Rule} {idx : Rule → Nat} {rules : List Rule}
    (h : ∀ r ∈ rules, look (idx r) = some r) : (rules.map idx).mapM look = some rules := by
  induction rules with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.mapM_cons, h r (by simp), ih (fun x hx => h x (by simp [hx]))]
    rfl

theorem Situation.decWith_encWith {look : Nat → Option Rule} {idx : Rule → Nat} (x : Situation)
    (h : ∀ r ∈ x.rules, look (idx r) = some r) : Situation.decWith look (Situation.encWith idx x) = some x := by
  simp (config := { proj := false }) [Situation.encWith, Situation.decWith, mapM_look h]

/-- Each distinct rule once, as JSON, and each one's place, by its text. -/
def rulePool (rules : List Rule) : Array Json × Std.HashMap String Nat :=
  rules.foldl (init := (#[], {})) fun (pool, places) r =>
    let j := enc r
    let k := j.render
    if places.contains k then (pool, places) else (pool.push j, places.insert k pool.size)

/-- A system with each distinct rule written once, in `rules`, and each
situation's rules as their places there; or, should a place not hold its rule,
as written in each situation. -/
instance : Coded System where
  enc sys :=
    let all := sys.root.rules ++ sys.situations.flatMap (·.rules)
    let (pool, places) := rulePool all
    let idx (r : Rule) := places.getD (enc r).render 0
    if all.all (fun r => decide (pool.toList[idx r]? = some (enc r))) then
      .obj [("rules", .arr pool.toList), ("root", Situation.encWith idx sys.root),
        ("situations", .arr (sys.situations.map (Situation.encWith idx))), ("maxDepth", enc sys.maxDepth)]
    else .obj [("root", enc sys.root), ("situations", enc sys.situations), ("maxDepth", enc sys.maxDepth)]
  dec
    | .obj [(_, .arr pool), (_, r), (_, .arr ss), (_, m)] => do
      let look (i : Nat) : Option Rule := pool[i]?.bind dec
      pure ⟨← Situation.decWith look r, ← ss.mapM (Situation.decWith look), ← dec m⟩
    | .obj [(_, a), (_, b), (_, c)] => do pure ⟨← dec a, ← dec b, ← dec c⟩
    | _ => none
  dec_enc sys := by
    simp only
    generalize hall : sys.root.rules ++ sys.situations.flatMap (·.rules) = all
    by_cases hv : (all.all fun r => decide ((rulePool all).1.toList[(rulePool all).2.getD (enc r).render 0]? =
        some (enc r))) = true
    · rw [ite_eq_left hv]
      have look_ok : ∀ r ∈ all,
          ((rulePool all).1.toList[(rulePool all).2.getD (enc r).render 0]?).bind dec = some r := by
        intro r hr
        rw [of_decide_eq_true (List.all_eq_true.mp hv r hr), Option.bind_some, dec_enc]
      have hroot : ∀ r ∈ sys.root.rules, r ∈ all := by intro r hr; rw [← hall]; simp [hr]
      have hsit : ∀ x ∈ sys.situations, ∀ r ∈ x.rules, r ∈ all := by
        intro x hx r hr; rw [← hall]; simp only [List.mem_append, List.mem_flatMap]; exact Or.inr ⟨x, hx, hr⟩
      have hr := Situation.decWith_encWith (look := fun i => ((rulePool all).1.toList[i]?).bind dec)
        (idx := fun r => (rulePool all).2.getD (enc r).render 0) sys.root (fun r h => look_ok r (hroot r h))
      have hss := mapM_map_self (f := Situation.decWith fun i => ((rulePool all).1.toList[i]?).bind dec)
        (g := Situation.encWith fun r => (rulePool all).2.getD (enc r).render 0) (l := sys.situations)
        (fun x hx => Situation.decWith_encWith x (fun r h => look_ok r (hsit x hx r h)))
      simp (config := { proj := false }) only [Option.bind_eq_bind, Option.pure_def, hr, hss,
        Option.bind_some, dec_enc]
    · rw [ite_eq_right hv]
      simp (config := { proj := false })

/-- The system as its decision table. -/
def _root_.Bid.System.table (sys : System) : Json := enc sys

/-- The system a decision table holds, if it holds one. -/
def _root_.Bid.System.ofTable (j : Json) : Option System := dec j

/-- Read back, a system's table is the system. -/
theorem _root_.Bid.System.ofTable_table (sys : System) : System.ofTable sys.table = some sys :=
  dec_enc sys

end Bid.Lower