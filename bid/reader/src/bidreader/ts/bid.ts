// `node bid.ts <folder> <id>`: a compiled system bidding as `bidc bid` runs,
// for checking one against the other.
//
// In: the folder `bidc emit --ts-out` wrote and a system's id; on standard input one case a line, an auction
// (`1H/P/1S`, `-` for the opening position), a tab, and a hand as thirteen
// two-letter cards, suit first (`SA HT C2 …`). Out: a line a case, the call and
// whether the system has one (`1S true`, `P false`); a bad line goes to
// standard error and the exit code is 1.

import { readFileSync } from 'node:fs'
import { resolve } from 'node:path'
import { type SystemEntry, segmentsOf } from './bidder.ts'
import { parseCall, segment } from './runtime.ts'

const [folder, id] = process.argv.slice(2)
if (!folder || !id) {
  process.stderr.write('usage: node bid.ts <folder> <id> < cases.tsv\n')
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
    const parts = line.split('\t')
    if (parts.length !== 2) throw new Error(`not an auction, a tab and a hand: ${line}`)
    const cards = parts[1].split(' ').filter((t) => t !== '')
    const call = bidder.bid(segmentsOf(parts[0]).map(parseCall), cards)
    out.push(call === null ? 'P false' : `${segment(call)} true`)
  } catch (e) {
    process.stderr.write(`bid: error: ${(e as Error).message}\n`)
    code = 1
  }
}
// `exitCode`, not `exit`: exiting at once loses output not yet written to a pipe.
process.stdout.write(out.length > 0 ? out.join('\n') + '\n' : '')
process.exitCode = code
