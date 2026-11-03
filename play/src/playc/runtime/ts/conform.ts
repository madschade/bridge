// Check the compiled TypeScript strategies against the conformance cases.
//
//   node conform.ts <out dir> [strategy]
//
// Reads `<out>/<id>/conformance.json` and runs `<out>/ts/<id>.ts` on every case,
// exactly as `conformance.verify` runs the Python runtime: the same rule must
// decide, naming the same candidates, judging them the same, and playing the
// same card. Prints one PASS/FAIL line per strategy; exits non-zero on any
// mismatch.

import { readdirSync, readFileSync, existsSync } from 'node:fs'
import { join, resolve } from 'node:path'
import { pathToFileURL } from 'node:url'
import type { Strategy, ViewJson } from './runtime.ts'

const TOLERANCE = 1e-9

type Case = {
  view: ViewJson
  seed: string
  at: string
  candidates: string[]
  values: Record<string, number>
  card: string
}

const [outArg, only] = process.argv.slice(2)
if (!outArg) {
  console.error('usage: node conform.ts <out dir> [strategy]')
  process.exit(2)
}
const out = resolve(outArg)
// The runtime the compiled modules import, not this directory's copy, so the
// views built here are the same classes they use.
const { Rng, View, dealBoard } = await import(pathToFileURL(join(out, 'ts', 'runtime.ts')).href)

let failed = false
for (const id of readdirSync(out).sort()) {
  if (only && id !== only) continue
  const file = join(out, id, 'conformance.json')
  if (!existsSync(file)) continue
  // Seeds are 64-bit and lose precision as JSON numbers: read them as strings.
  const text = readFileSync(file, 'utf8').replace(/"seed": (\d+)/g, '"seed": "$1"')
  const cases: Case[] = JSON.parse(text).cases
  const mod: Strategy = await import(pathToFileURL(join(out, 'ts', `${id}.ts`)).href)

  const problems: string[] = []
  cases.forEach((c, i) => {
    const d = mod.choose(View.fromJson(c.view), new Rng(BigInt(c.seed)))
    const got = Object.keys(d.values).sort()
    const want = Object.keys(c.values).sort()
    if (d.at !== c.at) {
      problems.push(`case ${i}: rule ${d.at}, expected ${c.at}`)
    } else if (JSON.stringify(d.candidates) !== JSON.stringify(c.candidates)) {
      problems.push(`case ${i}: candidates ${d.candidates}, expected ${c.candidates}`)
    } else if (
      JSON.stringify(got) !== JSON.stringify(want) ||
      want.some((k) => Math.abs(d.values[k] - c.values[k]) > TOLERANCE)
    ) {
      problems.push(
        `case ${i}: values ${JSON.stringify(d.values)}, expected ${JSON.stringify(c.values)}`,
      )
    } else if (d.card !== c.card) {
      problems.push(`case ${i}: chose ${d.card}, expected ${c.card}`)
    }
  })
  for (const p of problems) console.log(`  ${p}`)
  console.log(`${problems.length ? 'FAIL' : 'PASS'}  ${id} (ts): ${problems.length} mismatch(es)`)
  failed ||= problems.length > 0
}

// The boards `playc build` wrote from the Python runtime: dealt alike here.
const boards = join(out, 'boards.json')
if (!only && existsSync(boards)) {
  type Board = { seed: number; dealer: string; hands: Record<string, string[]> }
  const problems: string[] = []
  for (const b of (JSON.parse(readFileSync(boards, 'utf8')) as { boards: Board[] }).boards) {
    const got = dealBoard(b.seed)
    if (JSON.stringify(got) !== JSON.stringify({ dealer: b.dealer, hands: b.hands })) {
      problems.push(`board ${b.seed}: dealt differently`)
    }
  }
  for (const p of problems) console.log(`  ${p}`)
  console.log(`${problems.length ? 'FAIL' : 'PASS'}  boards (ts): ${problems.length} mismatch(es)`)
  failed ||= problems.length > 0
}
process.exit(failed ? 1 : 0)
