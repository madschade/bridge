import Bid.Surface.Load

/-!
A program as plain text, one declaration or rule per line, in the order it
was read: what `bidc dump` prints, to compare two readers of the same system.
-/

namespace Bid.Surface

def CallRule.dump (r : CallRule) : String :=
  let force := match r.force with
    | some "invite" => "invitational"
    | some "gf" => "game-forcing"
    | some w => w
    | none => ""
  s!"  RULE {r.pattern} | {r.needs} | p={r.priority} | if={r.guard} | @{r.tag} | force={force} | asking={r.asking} | agree={r.agree} | sets={" ".intercalate (r.sets.toArray.qsort (· < ·)).toList} | else={r.isElse}\n" ++
  s!"    SHOWS {"; ".intercalate r.shows}\n    DENIES {"; ".intercalate r.denies}\n    WHY {r.why}\n    ALIAS {r.alias} | INSTRUCTION {r.instruction}\n"

def Item.dump : Item → String
  | .rule r => r.dump
  | .use i _ =>
    let named := ", ".intercalate (i.named.map fun (k, v) => s!"{k}={v}")
    s!"  USE {i.name} ({", ".intercalate i.positional}) [{named}]\n"

def RuleSet.dump (rs : RuleSet) : String :=
  let kind := match rs.kind with | .block => "block" | .ladder => "ladder" | .root => "root" | .on => "on"
  s!"{kind.toUpper} {rs.name} ({", ".intercalate rs.params}) cover={rs.cover} fallback={rs.fallback} partial={rs.isPartial} domain={rs.domain} trump={rs.trump}\n" ++
    String.join (rs.items.map Item.dump)

def Program.dump (p : Program) : String :=
  s!"SYSTEM {p.systemId} | {p.name} | max-depth {p.maxDepth}\n" ++
  String.join ((p.defs.toArray.qsort (·.1 < ·.1)).toList.map fun (n, b, _) => s!"DEF {n} {b}\n") ++
  String.join ((p.consts.toArray.qsort (·.1 < ·.1)).toList.map fun (n, v, _) => s!"CONST {n} {v}\n") ++
  String.join ((p.blocks.toArray.qsort (·.1 < ·.1)).toList.map (·.2.dump)) ++
  String.join (p.root.toList.map RuleSet.dump) ++
  String.join (p.situations.map RuleSet.dump)

end Bid.Surface
