// `node calls.ts <folder> <id>`: each call a compiled system makes at each
// auction, with what it means there, for checking against `bidc build`'s tree.
//
// In: the folder `bidc emit --ts-out` wrote and a system's id; on standard input one auction a line
// (`1H/P/1S`, `-` for the opening position). Out: a line an auction, the calls
// as a JSON array of the tree's nodes (`System.calls`); a bad line goes to
// standard error and the exit code is 1.

import { readFileSync } from 'node:fs'
import { resolve } from 'node:path'
import { type SystemEntry, segmentsOf, optionJson } from './bidder.ts'
import { parseCall } from './runtime.ts'

const [folder, id] = process.argv.slice(2)
if (!folder || !id) {
  process.stderr.write('usage: node calls.ts <folder> <id> < auctions\n')
  process.exit(2)
}
const { systems } = (await import(resolve(folder, 'index.ts'))) as { systems: SystemEntry[] }
const entry = systems.find((s) => s.id === id)
if (!entry) {
  process.stderr.write(`no system ${id} in ${folder}\n`)
  process.exit(2)
}
const bidder = await entry.load()
const out: string[] = []
let code = 0
for (const raw of readFileSync(0, 'utf8').split('\n')) {
  const line = raw.trim()
  if (line === '') continue
  try {
    out.push(JSON.stringify(bidder.calls(segmentsOf(line).map(parseCall)).map(optionJson)))
  } catch (e) {
    process.stderr.write(`calls: error: ${(e as Error).message}\n`)
    code = 1
  }
}
// `exitCode`, not `exit`: exiting at once loses output not yet written to a pipe.
process.stdout.write(out.length > 0 ? out.join('\n') + '\n' : '')
process.exitCode = code
