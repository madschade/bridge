import Bid.Surface.Constraint

/-!
Constraints as written, printed, and read back. `Written` is a constraint as
its text says it, before the parser looks anything up; `Written.needs` is what
it means. `Written.toks` prints it as tokens, `,` and `|` chained to the left
and parentheses where an `and` or `or` stands inside another, and `render` as
text, a space between two tokens. Proved: the parser reads a printed
constraint's tokens, followed by anything but `,` or `|`, as its meaning
(`disjunction_toks`); the tokenizer reads printed text back as its tokens
(`go_render`); so `parseNeeds` reads a printed constraint as its meaning
(`parseNeeds_render`).
-/

namespace Bid.Surface


/-- A suit's letter, as constraints write it. -/
def suitLetter : Suit → String
  | .clubs => "C" | .diamonds => "D" | .hearts => "H" | .spades => "S"

/-- A constraint as written: a metric, a placed count or a partnership total
with its range, a comparison of two suits, a note, `any`, `never`, or an `and`
(`,`) or `or` (`|`) of two. -/
inductive Written where
  | any
  | never
  | note (s : String)
  | metric (m : Metric) (r : Range)
  | placed (p : Placed) (r : Range)
  | longer (a b : Suit) (orEqual : Bool)
  | total (t : Total) (r : Range)
  | and (a b : Written)
  | or (a b : Written)

/-- What a written constraint means. -/
def Written.needs : Written → Needs
  | .any => .plain .any
  | .never => .plain .never
  | .note s => .plain (.ofTerm { notes := [s] })
  | .metric m r => bounding m r
  | .placed p r => .plain (.ofTerm { placed := [(p, r)] })
  | .longer a b e => .plain (.ofTerm { longer := [⟨a, b, e⟩] })
  | .total t r => .total t r
  | .and a b => .and a.needs b.needs
  | .or a b => .or a.needs b.needs

/-- A range a constraint can write: a bound at one end or both, none below
zero. -/
def _root_.Bid.Range.Writable : Range → Prop
  | ⟨some lo, some hi⟩ => 0 ≤ lo ∧ 0 ≤ hi
  | ⟨some lo, none⟩ => 0 ≤ lo
  | ⟨none, some hi⟩ => 0 ≤ hi
  | ⟨none, none⟩ => False

/-- A metric a constraint names by a word: every one but `queensJacks`. -/
def _root_.Bid.Metric.Writable : Metric → Prop
  | .queensJacks => False
  | _ => True

/-- A written constraint the parser reads in `env`: its notes without a
quote, its ranges writable, its metrics named, a partnership total only where `env` allows them and `team-sp`
only in `env`'s trump. -/
def Written.Ok (env : Env) : Written → Prop
  | .any | .never | .longer .. => True
  | .note s => '"' ∉ s.toList
  | .metric m r => m.Writable ∧ r.Writable
  | .placed _ r => r.Writable
  | .total t r => env.totals = true ∧ r.Writable ∧ ∀ tr rd, t = .sp tr rd → env.trump = some tr
  | .and a b | .or a b => a.Ok env ∧ b.Ok env

/-- A range's tokens: `lo-hi`, `lo+` or `<=hi`. -/
def rangeToks : Range → List Token
  | ⟨some lo, some hi⟩ => [.num lo.toNat, .dash, .num hi.toNat]
  | ⟨some lo, none⟩ => [.num lo.toNat, .plus]
  | ⟨none, some hi⟩ => [.cmp "<=", .num hi.toNat]
  | ⟨none, none⟩ => []

/-- A metric's word, and `sp`'s trump in parentheses. -/
def metricToks : Metric → List Token
  | .hcp => [.word "hcp"]
  | .totalPoints => [.word "tp"]
  | .supportPoints t => [.word "sp", .op '(', .word (suitLetter t), .op ')']
  | .ruleOf20 => [.word "r20"]
  | .length s => [.word (suitLetter s)]
  | .shortness => [.word "short"]
  | .doubletons => [.word "doubletons"]
  | .aces => [.word "aces"]
  | .kings => [.word "kings"]
  | .queensJacks => []

/-- A placed count's word and suit. -/
def placedToks : Placed → List Token
  | .top s => [.word "top", .word (suitLetter s)]
  | .ak s => [.word "ak", .word (suitLetter s)]
  | .sideAk t => [.word "side-ak", .op '(', .word (suitLetter t), .op ')']

/-- A partnership total's word, and `team`'s suit. -/
def totalToks : Total → List Token
  | .aces => [.word "team-aces"]
  | .kings => [.word "team-kings"]
  | .length s => [.word "team", .word (suitLetter s)]
  | .hcp .least => [.word "team-hcp"]
  | .hcp .most => [.word "team-hcp-max"]
  | .hcp .middle => [.word "team-hcp-mid"]
  | .sp _ .least => [.word "team-sp"]
  | .sp _ .most => [.word "team-sp-max"]
  | .sp _ .middle => [.word "team-sp-mid"]

/-- A written constraint's tokens where it stands as an atom (`lvl` 0), as
one of a `,` chain (1), or as one of a `|` chain (2): an `and` inside an atom,
and an `or` inside a chain of either, in parentheses. -/
def Written.toksAt : Nat → Written → List Token
  | _, .any => [.word "any"]
  | _, .never => [.word "never"]
  | _, .note s => [.str s]
  | _, .metric m r => metricToks m ++ rangeToks r
  | _, .placed p r => placedToks p ++ rangeToks r
  | _, .longer a b e => [.word (suitLetter a), .cmp (if e then ">=" else ">"), .word (suitLetter b)]
  | _, .total t r => totalToks t ++ rangeToks r
  | lvl, .and a b =>
    let inner := a.toksAt 1 ++ .op ',' :: b.toksAt 0
    if 1 ≤ lvl then inner else .op '(' :: inner ++ [.op ')']
  | lvl, .or a b =>
    let inner := a.toksAt 2 ++ .op '|' :: b.toksAt 1
    if 2 ≤ lvl then inner else .op '(' :: inner ++ [.op ')']

/-- A written constraint's tokens. -/
def Written.toks (w : Written) : List Token := w.toksAt 2


/-! ### Reading back

The string facts the parser's tests need are settled by the kernel. -/

section ReadBack

attribute [local simp] Eat.strip Surface.take Surface.eat Surface.peek Surface.peek2 Eat.eat_cons Eat.take

theorem range_toks (loc : Loc) (r : Range) (hr : r.Writable) (rest : List Token) :
    Eat.strip (range loc (rangeToks r ++ rest)) = .ok (r, rest) := by
  rcases r with ⟨_ | lo, _ | hi⟩
  · exact hr.elim
  all_goals simp only [Range.Writable] at hr
  all_goals simp (config := { decide := true }) [rangeToks, range, number] <;> omega

private theorem lowers : "hcp".toLower = "hcp" ∧ "tp".toLower = "tp" ∧ "r20".toLower = "r20" ∧ "short".toLower = "short" ∧
    "doubletons".toLower = "doubletons" ∧ "aces".toLower = "aces" ∧ "kings".toLower = "kings" ∧
    "sp".toLower = "sp" ∧ "C".toLower = "c" ∧ "D".toLower = "d" ∧ "H".toLower = "h" ∧ "S".toLower = "s" := by
  decide +kernel

private theorem suits : suitOf "C" = some .clubs ∧ suitOf "D" = some .diamonds ∧ suitOf "H" = some .hearts ∧
    suitOf "S" = some .spades := by decide +kernel

theorem metric_word (env : Env) (loc : Loc) (m : Metric) (hm : m.Writable) (r : Range) (hr : r.Writable)
    (rest : List Token) :
    Eat.strip (word env loc (metricToks m ++ rangeToks r ++ rest)) = .ok (bounding m r, rest) := by
  obtain ⟨h, e⟩ := Eat.of_strip (range_toks loc r hr rest)
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, lc, ld, lh, ls⟩ := lowers
  cases m
  case queensJacks => exact hm.elim
  case length s =>
    obtain ⟨sc, sd, sh, ss⟩ := suits
    rcases r with ⟨_ | lo, _ | hi⟩
    · exact hr.elim
    all_goals simp only [rangeToks, List.cons_append, List.nil_append] at e
    all_goals cases s <;> simp (config := { decide := true }) [word, metricToks, suitLetter, metricWord,
      lengthOrComparison, rangeToks, lc, ld, lh, ls, sc, sd, sh, ss, e]
  case supportPoints t =>
    obtain ⟨sc, sd, sh, ss⟩ := suits
    cases t <;> simp (config := { decide := true }) [word, metricToks, suitLetter, metricWord, trumpOf, suit,
      sc, sd, sh, ss, l8, e]
  all_goals simp (config := { decide := true }) [word, metricToks, metricWord, l1, l2, l3, l4, l5, l6, l7, e]

private theorem lowers2 : "any".toLower = "any" ∧ "never".toLower = "never" ∧ "top".toLower = "top" ∧
    "ak".toLower = "ak" ∧ "side-ak".toLower = "side-ak" ∧ "team-aces".toLower = "team-aces" ∧
    "team-kings".toLower = "team-kings" ∧ "team".toLower = "team" ∧ "team-hcp".toLower = "team-hcp" ∧
    "team-hcp-max".toLower = "team-hcp-max" ∧ "team-hcp-mid".toLower = "team-hcp-mid" ∧
    "team-sp".toLower = "team-sp" ∧ "team-sp-max".toLower = "team-sp-max" ∧
    "team-sp-mid".toLower = "team-sp-mid" := by decide +kernel

private theorem dashes : dashParts ['h', 'c', 'p'] = ("hcp", "") ∧
    dashParts ['h', 'c', 'p', '-', 'm', 'a', 'x'] = ("hcp", "max") ∧
    dashParts ['h', 'c', 'p', '-', 'm', 'i', 'd'] = ("hcp", "mid") ∧
    dashParts ['s', 'p'] = ("sp", "") ∧
    dashParts ['s', 'p', '-', 'm', 'a', 'x'] = ("sp", "max") ∧
    dashParts ['s', 'p', '-', 'm', 'i', 'd'] = ("sp", "mid") := by decide +kernel

theorem placed_word (env : Env) (loc : Loc) (p : Placed) (r : Range) (hr : r.Writable) (rest : List Token) :
    Eat.strip (word env loc (placedToks p ++ rangeToks r ++ rest)) =
      .ok (.plain (.ofTerm { placed := [(p, r)] }), rest) := by
  obtain ⟨h, e⟩ := Eat.of_strip (range_toks loc r hr rest)
  obtain ⟨-, -, lt, la, ls, -⟩ := lowers2
  obtain ⟨sc, sd, sh, ss⟩ := suits
  cases p with
  | top s | ak s | sideAk s =>
    cases s <;> simp (config := { decide := true }) [word, placedToks, suitLetter, metricWord, trumpOf, suit,
      sc, sd, sh, ss, lt, la, ls, e]

theorem longer_word (env : Env) (loc : Loc) (a b : Suit) (o : Bool) (rest : List Token) :
    Eat.strip (word env loc ([.word (suitLetter a), .cmp (if o then ">=" else ">"), .word (suitLetter b)] ++ rest)) =
      .ok (.plain (.ofTerm { longer := [⟨a, b, o⟩] }), rest) := by
  obtain ⟨-, -, -, -, -, -, -, -, lc, ld, lh, ls⟩ := lowers
  obtain ⟨sc, sd, sh, ss⟩ := suits
  cases a <;> cases b <;> cases o <;> simp (config := { decide := true }) [word, suitLetter, metricWord,
    lengthOrComparison, suit, lc, ld, lh, ls, sc, sd, sh, ss]

theorem total_word (env : Env) (loc : Loc) (t : Total) (r : Range) (hr : r.Writable) (ht : env.totals = true)
    (hsp : ∀ tr rd, t = .sp tr rd → env.trump = some tr) (rest : List Token) :
    Eat.strip (word env loc (totalToks t ++ rangeToks r ++ rest)) = .ok (.total t r, rest) := by
  obtain ⟨h, e⟩ := Eat.of_strip (range_toks loc r hr rest)
  obtain ⟨-, -, -, -, -, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := lowers2
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := dashes
  obtain ⟨sc, sd, sh, ss⟩ := suits
  cases t with
  | aces | kings => simp (config := { decide := true }) [word, totalToks, metricWord, team, a1, a2, ht, e]
  | length s =>
    cases s <;> simp (config := { decide := true }) [word, totalToks, suitLetter, metricWord, team, suit,
      sc, sd, sh, ss, a3, ht, e]
  | hcp rd =>
    cases rd <;> simp (config := { decide := true }) [word, totalToks, metricWord, team, a4, a5, a6,
      d1, d2, d3, ht, e]
  | sp tr rd =>
    have := hsp tr rd rfl
    cases rd <;> simp (config := { decide := true }) [word, totalToks, metricWord, team, a7, a8, a9,
      d4, d5, d6, ht, this, e]

theorem simple_word (env : Env) (loc : Loc) (rest : List Token) :
    Eat.strip (word env loc (.word "any" :: rest)) = .ok (.plain .any, rest) ∧
    Eat.strip (word env loc (.word "never" :: rest)) = .ok (.plain .never, rest) ∧
    ∀ s, Eat.strip (word env loc (.str s :: rest)) = .ok (.plain (.ofTerm { notes := [s] }), rest) := by
  obtain ⟨l1, l2, -⟩ := lowers2
  refine ⟨?_, ?_, fun s => ?_⟩ <;> simp (config := { decide := true }) [word, l1, l2]

variable (env : Env) (loc : Loc)

theorem atom_word (ts : List Token) (h : ts.head? ≠ some (.op '(')) : atom env loc ts = word env loc ts := by
  rw [atom]
  intro r hr
  subst hr
  simp at h

theorem conj_of_atom {ts r : List Token} {x : Needs} (h : Eat.strip (atom env loc ts) = .ok (x, r)) :
    Eat.strip (conjunction env loc ts) = Eat.strip (conjunctionMore env loc x r) := by
  obtain ⟨hr, e⟩ := Eat.of_strip h
  rw [conjunction]
  simp only [bind, Except.bind, e]
  rcases conjunctionMore env loc x r with _ | ⟨b, r', h'⟩ <;> rfl

theorem disj_of_conj {ts r : List Token} {x : Needs} (h : Eat.strip (conjunction env loc ts) = .ok (x, r)) :
    Eat.strip (disjunction env loc ts) = Eat.strip (disjunctionMore env loc x r) := by
  obtain ⟨hr, e⟩ := Eat.of_strip h
  rw [disjunction]
  simp only [bind, Except.bind, e]
  rcases disjunctionMore env loc x r with _ | ⟨b, r', h'⟩ <;> rfl

theorem conjMore_comma {ts r : List Token} {out x : Needs} (h : Eat.strip (atom env loc ts) = .ok (x, r)) :
    Eat.strip (conjunctionMore env loc out (.op ',' :: ts)) = Eat.strip (conjunctionMore env loc (.and out x) r) := by
  obtain ⟨hr, e⟩ := Eat.of_strip h
  rw [conjunctionMore]
  simp only [bind, Except.bind, e]
  rcases conjunctionMore env loc (.and out x) r with _ | ⟨b, r', h'⟩ <;> rfl

theorem disjMore_bar {ts r : List Token} {out x : Needs} (h : Eat.strip (conjunction env loc ts) = .ok (x, r)) :
    Eat.strip (disjunctionMore env loc out (.op '|' :: ts)) = Eat.strip (disjunctionMore env loc (.or out x) r) := by
  obtain ⟨hr, e⟩ := Eat.of_strip h
  rw [disjunctionMore]
  simp only [bind, Except.bind, e]
  rcases disjunctionMore env loc (.or out x) r with _ | ⟨b, r', h'⟩ <;> rfl

theorem conjMore_stop (out : Needs) (r : List Token) (h : r.head? ≠ some (.op ',')) :
    Eat.strip (conjunctionMore env loc out r) = .ok (out, r) := by
  rw [conjunctionMore]
  · rfl
  · intro rest hr; subst hr; simp at h

theorem disjMore_stop (out : Needs) (r : List Token) (h : r.head? ≠ some (.op '|')) :
    Eat.strip (disjunctionMore env loc out r) = .ok (out, r) := by
  rw [disjunctionMore]
  · rfl
  · intro rest hr; subst hr; simp at h

theorem atom_paren {ts r : List Token} {x : Needs} (h : Eat.strip (disjunction env loc ts) = .ok (x, .op ')' :: r)) :
    Eat.strip (atom env loc (.op '(' :: ts)) = .ok (x, r) := by
  obtain ⟨hr, e⟩ := Eat.of_strip h
  rw [atom]
  simp only [bind, Except.bind, e]
  rfl

/-- A written constraint that is no `and` or `or` reads as an atom. -/
theorem leaf_atom (w : Written) (hw : w.Ok env) (hl : ∀ a b, w ≠ .and a b ∧ w ≠ .or a b) (rest : List Token) :
    Eat.strip (atom env loc (w.toksAt 0 ++ rest)) = .ok (w.needs, rest) := by
  cases w with
  | any => rw [atom_word]; exact (simple_word env loc rest).1; simp [Written.toksAt]
  | never => rw [atom_word]; exact (simple_word env loc rest).2.1; simp [Written.toksAt]
  | note s => rw [atom_word]; exact (simple_word env loc rest).2.2 s; simp [Written.toksAt]
  | metric m r =>
    rw [atom_word]
    · simpa [Written.toksAt, Written.needs, List.append_assoc] using metric_word env loc m hw.1 r hw.2 rest
    · cases m <;> simp [Written.toksAt, metricToks, Written.Ok, Metric.Writable] at hw ⊢
  | placed p r =>
    rw [atom_word]
    · simpa [Written.toksAt, Written.needs, List.append_assoc] using placed_word env loc p r hw rest
    · cases p <;> simp [Written.toksAt, placedToks]
  | longer a b o =>
    rw [atom_word]
    · simpa [Written.toksAt, Written.needs] using longer_word env loc a b o rest
    · simp [Written.toksAt]
  | total t r =>
    rw [atom_word]
    · simpa [Written.toksAt, Written.needs, List.append_assoc] using
        total_word env loc t r hw.2.1 hw.1 hw.2.2 rest
    · rcases t with s | rd | ⟨tr, rd⟩ | _ | _ <;> (try rcases rd) <;> simp [Written.toksAt, totalToks]
  | and a b => exact absurd rfl (hl a b).1
  | or a b => exact absurd rfl (hl a b).2

/-- Tokens that read as `x` as an atom read so as a `,` chain and a `|` chain,
the chains going on into what follows. -/
theorem chains_of_atom {ts : List Token} {x : Needs}
    (A : ∀ rest, Eat.strip (atom env loc (ts ++ rest)) = .ok (x, rest)) :
    (∀ rest, Eat.strip (conjunction env loc (ts ++ rest)) = Eat.strip (conjunctionMore env loc x rest)) ∧
    (∀ rest, rest.head? ≠ some (.op ',') →
      Eat.strip (disjunction env loc (ts ++ rest)) = Eat.strip (disjunctionMore env loc x rest)) := by
  have C := fun rest => conj_of_atom env loc (A rest)
  refine ⟨C, fun rest h => disj_of_conj env loc ?_⟩
  rw [C, conjMore_stop env loc x rest h]

/-- The parser reads a written constraint's tokens, followed by anything, as
the constraint's meaning: as an atom, as a `,` chain going on into what
follows, and as a `|` chain going on into what follows unless that is a `,`. -/
theorem reads (w : Written) (hw : w.Ok env) :
    (∀ rest, Eat.strip (atom env loc (w.toksAt 0 ++ rest)) = .ok (w.needs, rest)) ∧
    (∀ rest, Eat.strip (conjunction env loc (w.toksAt 1 ++ rest)) =
      Eat.strip (conjunctionMore env loc w.needs rest)) ∧
    (∀ rest, rest.head? ≠ some (.op ',') →
      Eat.strip (disjunction env loc (w.toksAt 2 ++ rest)) =
        Eat.strip (disjunctionMore env loc w.needs rest)) := by
  induction w with
  | and a b iha ihb =>
    obtain ⟨-, Ca, -⟩ := iha hw.1
    obtain ⟨Ab, -, -⟩ := ihb hw.2
    have C : ∀ rest, Eat.strip (conjunction env loc ((Written.and a b).toksAt 1 ++ rest)) =
        Eat.strip (conjunctionMore env loc (Written.and a b).needs rest) := by
      intro rest
      have : (Written.and a b).toksAt 1 ++ rest = a.toksAt 1 ++ (.op ',' :: (b.toksAt 0 ++ rest)) := by
        simp [Written.toksAt]
      rw [this, Ca, conjMore_comma env loc (Ab rest)]
      rfl
    have D : ∀ rest, rest.head? ≠ some (.op ',') →
        Eat.strip (disjunction env loc ((Written.and a b).toksAt 2 ++ rest)) =
          Eat.strip (disjunctionMore env loc (Written.and a b).needs rest) := by
      intro rest h
      apply disj_of_conj env loc
      have : (Written.and a b).toksAt 2 = (Written.and a b).toksAt 1 := by simp [Written.toksAt]
      rw [this, C, conjMore_stop env loc _ rest h]
    refine ⟨fun rest => ?_, C, D⟩
    have : (Written.and a b).toksAt 0 ++ rest =
        .op '(' :: ((Written.and a b).toksAt 2 ++ .op ')' :: rest) := by
      simp [Written.toksAt]
    rw [this]
    apply atom_paren env loc
    rw [D _ (by simp), disjMore_stop env loc _ _ (by simp)]
  | or a b iha ihb =>
    obtain ⟨-, -, Da⟩ := iha hw.1
    obtain ⟨-, Cb, -⟩ := ihb hw.2
    have D : ∀ rest, rest.head? ≠ some (.op ',') →
        Eat.strip (disjunction env loc ((Written.or a b).toksAt 2 ++ rest)) =
          Eat.strip (disjunctionMore env loc (Written.or a b).needs rest) := by
      intro rest h
      have : (Written.or a b).toksAt 2 ++ rest = a.toksAt 2 ++ (.op '|' :: (b.toksAt 1 ++ rest)) := by
        simp [Written.toksAt]
      rw [this, Da _ (by simp), disjMore_bar env loc (by rw [Cb, conjMore_stop env loc _ rest h])]
      rfl
    have A : ∀ rest, Eat.strip (atom env loc ((Written.or a b).toksAt 0 ++ rest)) =
        .ok ((Written.or a b).needs, rest) := by
      intro rest
      have : (Written.or a b).toksAt 0 ++ rest =
          .op '(' :: ((Written.or a b).toksAt 2 ++ .op ')' :: rest) := by
        simp [Written.toksAt]
      rw [this]
      apply atom_paren env loc
      rw [D _ (by simp), disjMore_stop env loc _ _ (by simp)]
    have : (Written.or a b).toksAt 1 = (Written.or a b).toksAt 0 := by simp [Written.toksAt]
    refine ⟨A, fun rest => ?_, D⟩
    rw [this]
    exact (chains_of_atom env loc A).1 rest
  | _ =>
    have A := leaf_atom env loc _ hw (by simp)
    exact ⟨A, (chains_of_atom env loc A).1, (chains_of_atom env loc A).2⟩

/-- The parser reads a written constraint's tokens, followed by anything but a
`,` or `|`, as the constraint's meaning, leaving what follows. -/
theorem disjunction_toks (w : Written) (hw : w.Ok env) (rest : List Token)
    (h1 : rest.head? ≠ some (.op ',')) (h2 : rest.head? ≠ some (.op '|')) :
    Eat.strip (disjunction env loc (w.toks ++ rest)) = .ok (w.needs, rest) := by
  rw [Written.toks, (reads env loc w hw).2.2 rest h1, disjMore_stop env loc _ rest h2]


end ReadBack

/-! ### Text

Tokens are printed as text with a space between two; numbers in decimal
(`natDigits`). Proved: the tokenizer reads the text back as the tokens
(`go_render`), and `trim` leaves it alone (`trim_of`). -/

section Text

/-- The decimal digit `d`, below ten. -/
def digitChar (d : Nat) : Char := Char.ofNat (48 + d)

/-- `n` in decimal digits. -/
def natDigits (n : Nat) : List Char :=
  if n < 10 then [digitChar n] else natDigits (n / 10) ++ [digitChar (n % 10)]
termination_by n
decreasing_by omega

theorem digit_facts : ∀ d, d < 10 → (digitChar d).toNat = 48 + d ∧ (digitChar d).isDigit = true ∧
    (digitChar d).isWhitespace = false ∧ isWordStart (digitChar d) = false ∧ digitChar d ≠ '"' ∧
    digitChar d ≠ '(' ∧ digitChar d ≠ ')' ∧ digitChar d ≠ ',' ∧ digitChar d ≠ '|' ∧
    digitChar d ≠ '>' ∧ digitChar d ≠ '<' := by decide

theorem natDigits_value (n : Nat) : digitsValue (natDigits n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [natDigits]
    split
    · have := (digit_facts n ‹_›).1
      simp [digitsValue, this]
    · rename_i h
      have := ih (n / 10) (by omega)
      simp only [digitsValue, List.foldl_append, List.foldl_cons, List.foldl_nil] at this ⊢
      have h2 := (digit_facts (n % 10) (by omega)).1
      have h0 : '0'.toNat = 48 := rfl
      simp only [h2, h0] at *
      omega

theorem natDigits_mem (n : Nat) : ∀ c ∈ natDigits n, ∃ d, d < 10 ∧ c = digitChar d := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [natDigits]
    split
    · intro c hc; simp at hc; exact ⟨n, ‹_›, hc⟩
    · intro c hc
      simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | hc
      · exact ih (n / 10) (by omega) c hc
      · exact ⟨n % 10, by omega, hc⟩

theorem natDigits_ne_nil (n : Nat) : natDigits n ≠ [] := by
  rw [natDigits]; split <;> simp

/-- A token's characters. -/
def Token.chars : Token → List Char
  | .str s => '"' :: s.toList ++ ['"']
  | .op c => [c]
  | .cmp s => s.toList
  | .word s => s.toList
  | .num n => natDigits n
  | .plus => ['+']
  | .dash => ['-']

/-- A token whose characters the tokenizer reads as it: a word starting as
words do, a note without a quote in it, and only the operators and
comparisons there are. -/
def Token.Lexable : Token → Prop
  | .str s => '"' ∉ s.toList
  | .op c => c = '(' ∨ c = ')' ∨ c = ',' ∨ c = '|'
  | .cmp s => s = ">" ∨ s = "<" ∨ s = ">=" ∨ s = "<="
  | .word s => ∃ c cs, s.toList = c :: cs ∧ isWordStart c = true ∧ ∀ d ∈ cs, isWordChar d = true
  | .num _ | .plus | .dash => True

theorem ne_lit {p : Char → Bool} {c x : Char} (hc : p c = true) (hx : p x = false) : c ≠ x := by
  rintro rfl; simp_all

theorem stop_at {p : Char → Bool} {l next : List Char} (hl : ∀ a ∈ l, p a = true)
    (hn : ∀ x, next.head? = some x → p x = false) :
    (l ++ next).takeWhile p = l ∧ (l ++ next).dropWhile p = next := by
  induction l with
  | nil =>
    cases next with
    | nil => simp
    | cons x xs => have := hn x rfl; simp [this]
  | cons a l ih =>
    have ha := hl a (by simp)
    obtain ⟨h1, h2⟩ := ih (fun b hb => hl b (by simp [hb]))
    simp [ha, h1, h2]

theorem go_token (loc : Loc) (t : Token) (ht : t.Lexable) (next : List Char)
    (hn : ∀ x, next.head? = some x → x = ' ') (acc : List Token) (f : Nat) :
    tokenize.go loc (t.chars ++ next) acc (f + 1) = tokenize.go loc next (t :: acc) f := by
  cases t with
  | word s =>
    obtain ⟨c, cs, hs, hc, hcs⟩ := ht
    have n1 := ne_lit hc (x := ' ') (by decide)
    have n2 := ne_lit hc (x := '\t') (by decide)
    have n3 := ne_lit hc (x := '\r') (by decide)
    have n4 := ne_lit hc (x := '\n') (by decide)
    have n5 := ne_lit hc (x := '"') (by decide)
    have n6 := ne_lit hc (x := '(') (by decide)
    have n7 := ne_lit hc (x := ')') (by decide)
    have n8 := ne_lit hc (x := ',') (by decide)
    have n9 := ne_lit hc (x := '|') (by decide)
    have n10 := ne_lit hc (x := '>') (by decide)
    have n11 := ne_lit hc (x := '<') (by decide)
    obtain ⟨h1, h2⟩ := stop_at (p := isWordChar) (l := cs) (next := next) hcs
      (fun x hx => by rw [hn x hx]; decide)
    simp only [Token.chars, hs, List.cons_append]
    simp [tokenize.go, Char.isWhitespace, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, hc, h1, h2, ← hs]
  | num n =>
    obtain ⟨d, ds, hd⟩ : ∃ d ds, natDigits n = d :: ds := by
      cases h : natDigits n with
      | nil => exact absurd h (natDigits_ne_nil n)
      | cons d ds => exact ⟨d, ds, rfl⟩
    obtain ⟨k, hk, rfl⟩ := natDigits_mem n d (by simp [hd])
    obtain ⟨-, -, w1, w2, w3, w4, w5, w6, w7, w8, w9⟩ := digit_facts k hk
    have hdig : (digitChar k).isDigit = true := (digit_facts k hk).2.1
    have hds : ∀ a ∈ ds, a.isDigit = true := by
      intro a ha
      obtain ⟨j, hj, rfl⟩ := natDigits_mem n a (by simp [hd, ha])
      exact (digit_facts j hj).2.1
    obtain ⟨h1, h2⟩ := stop_at (p := Char.isDigit) (l := ds) (next := next) hds
      (fun x hx => by rw [hn x hx]; decide)
    have hv : digitsValue (digitChar k :: ds) = n := by rw [← hd]; exact natDigits_value n
    simp only [Token.chars, hd, List.cons_append]
    simp [tokenize.go, w1, w2, w3, w4, w5, w6, w7, w8, w9, hdig, h1, h2, hv]
  | str s =>
    obtain ⟨h1, h2⟩ := stop_at (p := (· != '"')) (l := s.toList) (next := '"' :: next)
      (fun a ha => by
        have : a ≠ '"' := fun h => ht (h ▸ ha)
        simpa using this)
      (fun x hx => by simp at hx; simp [← hx])
    simp only [Token.chars, List.cons_append, List.append_assoc]
    simp [tokenize.go, h1, h2]
  | op c =>
    rcases ht with rfl | rfl | rfl | rfl <;> simp [Token.chars, tokenize.go]
  | cmp s =>
    have hn' : ∀ more, next ≠ '=' :: more := by
      intro more h; subst h; have := hn '=' rfl; exact absurd this (by decide)
    rcases ht with rfl | rfl | rfl | rfl
    all_goals
      cases next with
      | nil => simp [Token.chars, tokenize.go] <;> decide
      | cons x xs =>
        have := hn x rfl; subst this
        simp [Token.chars, tokenize.go] <;> decide
  | plus => simp (config := { decide := true }) [Token.chars, tokenize.go]
  | dash => simp (config := { decide := true }) [Token.chars, tokenize.go]


/-- Tokens as text: each token's characters, a space between two. -/
def renderChars : List Token → List Char
  | [] => []
  | [t] => t.chars
  | t :: ts => t.chars ++ ' ' :: renderChars ts

/-- Tokens as text. -/
def render (ts : List Token) : String := String.ofList (renderChars ts)

theorem chars_ne_nil (t : Token) (ht : t.Lexable) : t.chars ≠ [] := by
  cases t with
  | word s => obtain ⟨c, cs, hs, -⟩ := ht; simp [Token.chars, hs]
  | num n => exact natDigits_ne_nil n
  | cmp s => rcases ht with rfl | rfl | rfl | rfl <;> decide
  | _ => simp [Token.chars]

theorem go_nil (loc : Loc) (acc : List Token) (f : Nat) : tokenize.go loc [] acc f = .ok acc.reverse := by
  cases f <;> rfl

theorem go_space (loc : Loc) (cs : List Char) (acc : List Token) (f : Nat) :
    tokenize.go loc (' ' :: cs) acc (f + 1) = tokenize.go loc cs acc f := by
  simp (config := { decide := true }) [tokenize.go]

/-- The tokenizer reads printed tokens back, given fuel for their characters. -/
theorem go_render (loc : Loc) (ts : List Token) (hts : ∀ t ∈ ts, t.Lexable) (acc : List Token) (f : Nat)
    (hf : (renderChars ts).length ≤ f) : tokenize.go loc (renderChars ts) acc f = .ok (acc.reverse ++ ts) := by
  induction ts generalizing acc f with
  | nil => simp [renderChars, go_nil]
  | cons t ts ih =>
    have ht := hts t (by simp)
    have hne := chars_ne_nil t ht
    cases ts with
    | nil =>
      obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by
        have : t.chars.length ≠ 0 := by simpa using hne
        simp [renderChars] at hf; omega⟩
      have := go_token loc t ht [] (by simp) acc f
      simp only [List.append_nil] at this
      simp [renderChars, this, go_nil]
    | cons t2 ts =>
      have hlen : t.chars.length ≠ 0 := by simpa using hne
      simp only [renderChars] at hf ⊢
      simp only [List.length_append, List.length_cons] at hf
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
      rw [go_token loc t ht _ (by simp) acc (g + 1), go_space]
      rw [ih (fun x hx => hts x (List.mem_cons_of_mem _ hx)) (t :: acc) g (by omega)]
      simp

/-- Text that starts and ends with no whitespace is its own trim. -/
theorem trim_of (cs : List Char) (h1 : ∀ x, cs.head? = some x → x.isWhitespace = false)
    (h2 : ∀ x, cs.getLast? = some x → x.isWhitespace = false) : trim (String.ofList cs) = String.ofList cs := by
  have e1 : cs.dropWhile Char.isWhitespace = cs := by
    cases cs with
    | nil => rfl
    | cons x xs => simp [List.dropWhile, h1 x rfl]
  have e2 : cs.reverse.dropWhile Char.isWhitespace = cs.reverse := by
    cases h : cs.reverse with
    | nil => rfl
    | cons x xs =>
      have : cs.getLast? = some x := by rw [← List.head?_reverse, h]; rfl
      simp [List.dropWhile, h2 x this]
  simp only [trim, String.toList_ofList, e1, e2, List.reverse_reverse]

/-- Characters none of which is whitespace start and end with none. -/
theorem ends_of_all (l : List Char) (h : ∀ x ∈ l, x.isWhitespace = false) :
    (∀ x, l.head? = some x → x.isWhitespace = false) ∧ (∀ x, l.getLast? = some x → x.isWhitespace = false) :=
  ⟨fun x hx => h x (List.mem_of_head? hx), fun x hx => h x (List.mem_of_getLast? hx)⟩

theorem not_ws {p : Char → Bool} {c : Char} (hc : p c = true) (h1 : p ' ' = false) (h2 : p '\t' = false)
    (h3 : p '\r' = false) (h4 : p '\n' = false) : c.isWhitespace = false := by
  simp [Char.isWhitespace, ne_lit hc h1, ne_lit hc h2, ne_lit hc h3, ne_lit hc h4]

/-- No character a word, number, operator or comparison prints is whitespace;
a note's first and last are its quotes. -/
theorem ends (t : Token) (ht : t.Lexable) :
    (∀ x, t.chars.head? = some x → x.isWhitespace = false) ∧
    (∀ x, t.chars.getLast? = some x → x.isWhitespace = false) := by
  cases t with
  | word s =>
    obtain ⟨c, cs, hs, hc, hcs⟩ := ht
    apply ends_of_all
    intro x hx
    simp only [Token.chars, hs, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact not_ws hc (by decide) (by decide) (by decide) (by decide)
    · exact not_ws (hcs x hx) (by decide) (by decide) (by decide) (by decide)
  | num n =>
    apply ends_of_all
    intro x hx
    obtain ⟨k, hk, rfl⟩ := natDigits_mem n x hx
    exact (digit_facts k hk).2.2.1
  | str s => exact ⟨fun x hx => by simp [Token.chars] at hx; subst hx; decide,
      fun x hx => by
        rw [Token.chars, show '"' :: s.toList ++ ['"'] = ('"' :: s.toList) ++ ['"'] from rfl,
          List.getLast?_concat] at hx
        cases hx; decide⟩
  | op c => apply ends_of_all; rcases ht with rfl | rfl | rfl | rfl <;> decide
  | cmp s => apply ends_of_all; rcases ht with rfl | rfl | rfl | rfl <;> decide
  | plus | dash => apply ends_of_all; decide

theorem render_ends (ts : List Token) (hts : ∀ t ∈ ts, t.Lexable) :
    (∀ x, (renderChars ts).head? = some x → x.isWhitespace = false) ∧
    (∀ x, (renderChars ts).getLast? = some x → x.isWhitespace = false) := by
  induction ts with
  | nil => simp [renderChars]
  | cons t ts ih =>
    have ht := hts t (by simp)
    obtain ⟨e1, e2⟩ := ends t ht
    have hne := chars_ne_nil t ht
    obtain ⟨i1, i2⟩ := ih (fun x hx => hts x (List.mem_cons_of_mem _ hx))
    cases ts with
    | nil => exact ⟨e1, e2⟩
    | cons t2 ts =>
      refine ⟨fun x hx => e1 x ?_, fun x hx => i2 x ?_⟩
      · simp only [renderChars, List.head?_append] at hx
        cases h : t.chars with
        | nil => exact absurd h hne
        | cons y ys => simp [h] at hx ⊢; exact hx
      · have hR : renderChars (t2 :: ts) ≠ [] := by
          have := chars_ne_nil t2 (hts t2 (by simp))
          cases ts <;> simp [renderChars, this]
        simp only [renderChars] at hx
        rw [show t.chars ++ ' ' :: renderChars (t2 :: ts) = (t.chars ++ [' ']) ++ renderChars (t2 :: ts) by simp,
          List.getLast?_append] at hx
        cases h : (renderChars (t2 :: ts)).getLast? with
        | none => simp at h; exact absurd h hR
        | some y => rw [h] at hx; simp at hx; rw [← hx]


end Text

/-! ### Constraints as text -/

section Constraints

/-- Whether `s` reads as one word: a letter or `_`, then letters, digits, `_`
and `-`. -/
def wordOk (s : String) : Bool :=
  match s.toList with
  | c :: cs => isWordStart c && cs.all isWordChar
  | [] => false

/-- Whether a token's characters read as it (`Token.Lexable`). -/
def Token.lexOk : Token → Bool
  | .str s => !s.toList.contains '"'
  | .op c => c == '(' || c == ')' || c == ',' || c == '|'
  | .cmp s => s == ">" || s == "<" || s == ">=" || s == "<="
  | .word s => wordOk s
  | .num _ | .plus | .dash => true

theorem Token.lexable_of_lexOk (t : Token) (h : t.lexOk = true) : t.Lexable := by
  cases t with
  | word s =>
    simp only [lexOk, wordOk] at h
    split at h
    · rename_i c cs hs
      simp only [Bool.and_eq_true, List.all_eq_true] at h
      exact ⟨c, cs, hs, h.1, h.2⟩
    · exact absurd h (by simp)
  | str s => simpa [lexOk, Lexable] using h
  | op c => simpa [lexOk, Lexable, or_assoc] using h
  | cmp s => simpa [lexOk, Lexable, or_assoc] using h
  | num _ | plus | dash => trivial

private theorem printed_words : wordOk "any" = true ∧
    wordOk "never" = true ∧
    wordOk "hcp" = true ∧
    wordOk "tp" = true ∧
    wordOk "sp" = true ∧
    wordOk "r20" = true ∧
    wordOk "short" = true ∧
    wordOk "doubletons" = true ∧
    wordOk "aces" = true ∧
    wordOk "kings" = true ∧
    wordOk "top" = true ∧
    wordOk "ak" = true ∧
    wordOk "side-ak" = true ∧
    wordOk "team-aces" = true ∧
    wordOk "team-kings" = true ∧
    wordOk "team" = true ∧
    wordOk "team-hcp" = true ∧
    wordOk "team-hcp-max" = true ∧
    wordOk "team-hcp-mid" = true ∧
    wordOk "team-sp" = true ∧
    wordOk "team-sp-max" = true ∧
    wordOk "team-sp-mid" = true ∧
    wordOk "C" = true ∧
    wordOk "D" = true ∧
    wordOk "H" = true ∧
    wordOk "S" = true := by decide +kernel

theorem toksAt_lexOk (env : Env) (w : Written) (hw : w.Ok env) (lvl : Nat) :
    (w.toksAt lvl).all Token.lexOk = true := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25⟩ := printed_words
  have range_ok : ∀ r, (rangeToks r).all Token.lexOk = true := by
    rintro ⟨_ | lo, _ | hi⟩ <;> simp [rangeToks, Token.lexOk]
  induction w generalizing lvl with
  | and a b iha ihb =>
    have ha := iha hw.1 1; have hb := ihb hw.2 0
    simp only [Written.toksAt]
    split <;> simp [List.all_append, List.all_cons, ha, hb, Token.lexOk]
  | or a b iha ihb =>
    have ha := iha hw.1 2; have hb := ihb hw.2 1
    simp only [Written.toksAt]
    split <;> simp [List.all_append, List.all_cons, ha, hb, Token.lexOk]
  | note s => simpa [Written.toksAt, Token.lexOk, Written.Ok] using hw
  | metric m r =>
    have := range_ok r
    cases m <;> (try rename_i t; cases t) <;> simp_all [Written.toksAt, metricToks, suitLetter, Token.lexOk]
  | placed p r =>
    have := range_ok r
    cases p <;> rename_i t <;> cases t <;> simp_all [Written.toksAt, placedToks, suitLetter, Token.lexOk]
  | longer a b o =>
    cases a <;> cases b <;> cases o <;> simp_all [Written.toksAt, suitLetter, Token.lexOk]
  | total t r =>
    have := range_ok r
    rcases t with s | rd | ⟨tr, rd⟩ | _ | _ <;> (try cases s) <;> (try cases rd) <;>
      simp_all [Written.toksAt, totalToks, suitLetter, Token.lexOk]
  | any | never => simp_all [Written.toksAt, Token.lexOk]

theorem toksAt_ne_nil (env : Env) (w : Written) (hw : w.Ok env) (lvl : Nat) : w.toksAt lvl ≠ [] := by
  cases w with
  | metric m r => cases m <;> simp_all [Written.toksAt, metricToks, Written.Ok, Metric.Writable]
  | placed p r => cases p <;> simp [Written.toksAt, placedToks]
  | total t r => rcases t with s | rd | ⟨tr, rd⟩ | _ | _ <;> (try cases rd) <;> simp [Written.toksAt, totalToks]
  | and a b => simp only [Written.toksAt]; split <;> simp
  | or a b => simp only [Written.toksAt]; split <;> simp
  | _ => simp [Written.toksAt]

theorem renderChars_ne_nil (ts : List Token) (hts : ∀ t ∈ ts, t.Lexable) (h : ts ≠ []) : renderChars ts ≠ [] := by
  rcases ts with _ | ⟨t, _ | ⟨t2, ts⟩⟩
  · exact absurd rfl h
  · exact chars_ne_nil t (hts t (by simp))
  · simp [renderChars, chars_ne_nil t (hts t (by simp))]

/-- `parseNeeds` reads a written constraint's printed text as the constraint's
meaning. -/
theorem parseNeeds_render (env : Env) (loc : Loc) (w : Written) (hw : w.Ok env) :
    parseNeeds (render w.toks) env loc = .ok w.needs := by
  have hlex : ∀ t ∈ w.toks, t.Lexable := fun t ht =>
    Token.lexable_of_lexOk t (List.all_eq_true.mp (toksAt_lexOk env w hw 2) t ht)
  have hne := renderChars_ne_nil _ hlex (toksAt_ne_nil env w hw 2)
  obtain ⟨e1, e2⟩ := render_ends _ hlex
  have hgo := go_render loc w.toks hlex [] ((renderChars w.toks).length + 1) (by omega)
  have hs := disjunction_toks env loc w hw [] (by simp) (by simp)
  rw [List.append_nil] at hs
  obtain ⟨h, hd⟩ := Eat.of_strip hs
  have hempty : (String.ofList (renderChars w.toks)).isEmpty = false := by
    simpa [String.isEmpty_iff] using hne
  simp only [parseNeeds, render, trim_of _ e1 e2, hempty, tokenize, String.toList_ofList,
    String.length_ofList, hgo, List.reverse_nil, List.nil_append]
  simp only [Bool.false_eq_true, ite_false, bind, Except.bind, hd]
  rfl

end Constraints

end Bid.Surface
