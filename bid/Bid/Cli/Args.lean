/-!
# Command-line arguments

In: the words after `bidc`, and what a command takes: flags, options with a
value, short names for some, and positional arguments. Out: what was given, or
what is wrong with it.

As `argparse` reads them: `--name value` or `--name=value`, options in any
order, positionals where no option is.
-/

namespace Bid.Cli

/-- What a command takes. -/
structure Spec where
  /-- Options with no value: `--force`. -/
  flags : List String := []
  /-- Options with a value: `--to <dir>`. -/
  values : List String := []
  /-- Short names: `("-y", "--yes")`. -/
  short : List (String × String) := []
  /-- How many positional arguments it takes at most. -/
  positionals : Nat := 0
  /-- Options it cannot do without. -/
  required : List String := []

/-- What a command was given. -/
structure Given where
  flags : List String := []
  values : List (String × String) := []
  positionals : List String := []

namespace Given

def has (g : Given) (flag : String) : Bool := g.flags.contains flag

def get? (g : Given) (name : String) : Option String := (g.values.find? (·.1 == name)).map (·.2)

/-- Every value given for `name`, in order: an option that may repeat. -/
def getAll (g : Given) (name : String) : List String := (g.values.filter (·.1 == name)).map (·.2)

/-- The number given for `name`, if any. -/
def nat? (g : Given) (name : String) : Except String (Option Nat) :=
  match g.get? name with
  | none => .ok none
  | some v => match v.toNat? with
    | some n => .ok (some n)
    | none => .error s!"argument {name}: invalid int value: '{v}'"

end Given

/-- `words` read by `spec`. -/
def parse (spec : Spec) (words : List String) : Except String Given := go words {}
where
  go : List String → Given → Except String Given
    | [], g =>
      match spec.required.filter fun r => !g.values.any (·.1 == r) with
      | [] => .ok { g with flags := g.flags.reverse, values := g.values.reverse, positionals := g.positionals.reverse }
      | missing => .error s!"the following arguments are required: {", ".intercalate missing}"
    | w :: rest, g =>
      let w := (spec.short.find? (·.1 == w)).map (·.2) |>.getD w
      if w.startsWith "-" && w.length > 1 then
        let (name, inline) := match w.splitOn "=" with
          | [n] => (n, none)
          | n :: v => (n, some ("=".intercalate v))
          | [] => (w, none)
        if spec.flags.contains name then
          if inline.isSome then .error s!"argument {name}: ignored explicit argument '{inline.get!}'"
          else go rest { g with flags := name :: g.flags }
        else if spec.values.contains name then
          match inline, _h : rest with
          | some v, _ => go rest { g with values := (name, v) :: g.values }
          | none, v :: rest' => go rest' { g with values := (name, v) :: g.values }
          | none, [] => .error s!"argument {name}: expected one argument"
        else .error s!"unrecognized arguments: {w}"
      else if g.positionals.length < spec.positionals then
        go rest { g with positionals := w :: g.positionals }
      else .error s!"unrecognized arguments: {w}"
  termination_by ws => ws.length
  decreasing_by all_goals simp_all <;> omega

end Bid.Cli
