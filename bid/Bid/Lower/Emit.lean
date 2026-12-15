import Bid.Lower.Table

/-!
# The generated modules

In: each system's id, title, summary and decision table (`System.table`). Out:
the system as a Python module and a TypeScript module, each a class named for
the system, `Sayc` for `sayc`, that extends the language's `System`, holding
the table (as its `TABLE` in TypeScript, in a file beside the module in
Python); and an index module for each language naming every system, each
module imported only when its system is loaded. The `System` class is imported, not written: `bidreader.bidder` in
Python, `bidder.ts` in TypeScript. Nothing here decides a call.

Strings are written as JSON string literals, which Python and TypeScript read
as the same string: the table's text, the title, the summary.
-/

namespace Bid.Lower

open Bid Bid.Build

/-- What a module emits for one system. -/
structure Emitted where
  id : String
  title : String
  summary : String
  table : Json

/-- The class a system's module defines: its id in words, each capitalised.
`sayc-booklet` is `SaycBooklet`. -/
def className (id : String) : String :=
  String.join ((id.splitOn "-").map String.capitalize)

/-- The name of a system's Python module: its id with `_` for `-`. -/
def pythonModule (id : String) : String := id.replace "-" "_"

/-- What a module says it is, a line for each language's comments. -/
def headline (id : String) : String :=
  s!"The {id} bidding system, compiled by bidc from its .bid files. Generated: not to be edited."

/-- The file beside a system's Python module that holds its decision table:
compiling a module with the table in it as a string would take tens of
megabytes. -/
def pythonTable (id : String) : String := s!"{pythonModule id}.json"

/-- A system's Python module. -/
def python (e : Emitted) : String :=
  let cls := className e.id
  s!"\"\"\"{headline e.id}

`{cls}().bid(auction, hand)`: the call the system makes, or None.
\"\"\"

from pathlib import Path

from bidreader.bidder import System


class {cls}(System):
    id = {Json.quote e.id}
    title = {Json.quote e.title}
    summary = {Json.quote e.summary}

    @classmethod
    def table_text(cls) -> str:
        return Path(__file__).with_name({Json.quote (pythonTable e.id)}).read_text(encoding=\"utf-8\")
"

/-- The Python index: every system, in the order given, each module imported
only when its system is loaded (`SystemEntry.load`). -/
def pythonIndex (systems : List Emitted) : String :=
  let entry (e : Emitted) :=
    s!"    SystemEntry(
        id={Json.quote e.id},
        title={Json.quote e.title},
        summary={Json.quote e.summary},
        module=f\"\{__package__}.{pythonModule e.id}\",
        name={Json.quote (className e.id)},
    ),
"
  s!"\"\"\"Every bidding system bidc compiled, by id. Generated: not to be edited.\"\"\"

from bidreader.bidder import SystemEntry

SYSTEMS: list[SystemEntry] = [
{String.join (systems.map entry)}]
"

/-- A system's TypeScript module, importing `System` from `bidder.ts` beside it. -/
def typescript (e : Emitted) : String :=
  let cls := className e.id
  s!"// {headline e.id}
//
// `new {cls}().bid(auction, hand)`: the call the system makes, or null.

import \{ System } from './bidder.ts'

export class {cls} extends System \{
  static override readonly id = {Json.quote e.id}
  static override readonly title = {Json.quote e.title}
  static override readonly summary = {Json.quote e.summary}
  static override readonly TABLE = {Json.quote e.table.render}
}
"

/-- The TypeScript index: every system's id, title and summary, in the order
given, each loading its module only when asked for it. -/
def typescriptIndex (systems : List Emitted) : String :=
  let entry (e : Emitted) :=
    s!"  \{
    id: {Json.quote e.id},
    title: {Json.quote e.title},
    summary: {Json.quote e.summary},
    load: () => import('./{e.id}.ts').then((m) => new m.{className e.id}()),
  },
"
  s!"// Every bidding system bidc compiled, by id. Generated: not to be edited.

import type \{ SystemEntry } from './bidder.ts'

export const systems: SystemEntry[] = [
{String.join (systems.map entry)}]
"

end Bid.Lower
