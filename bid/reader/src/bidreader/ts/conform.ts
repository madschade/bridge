// Check the TypeScript bidding runtime against the conformance cases.
//
//   node conform.ts <dir>
//
// Reads `<dir>/conformance.json` and runs `<dir>/runtime.ts` on every case,
// as `bidreader.runtime.verify` runs Python: the same facts and valuations of
// each hand, the same hands meeting each `when`, the same legal calls, end and
// contract after each call of each auction, and the same result text. Prints
// one PASS/FAIL line; exits non-zero on any mismatch.

import { readFileSync } from 'node:fs'
import { join, resolve } from 'node:path'
import { pathToFileURL } from 'node:url'
import type * as Runtime from './runtime.ts'

const [dirArg] = process.argv.slice(2)
if (!dirArg) {
  console.error('usage: node conform.ts <dir>')
  process.exit(2)
}
const dir = resolve(dirArg)
const R: typeof Runtime = await import(pathToFileURL(join(dir, 'runtime.ts')).href)
type Suit = Runtime.Suit

type Facts = {
  cards: string[]
  hcp: number
  length: Record<Suit, number>
  aces: number
  kings: number
  top: Record<Suit, number>
  ak: Record<Suit, number>
  shortest: number
  doubletons: number
  lengthPoints: number
  totalPoints: number
  ruleOf20: number
  shortSuitPoints: Record<Suit, number>
  supportPoints: Record<Suit, number>
  sideAk: Record<Suit, number>
}
type Step = { calls: number; seat: string; finished: boolean; legal: string[]; contract: Runtime.Contract | null }
type Cases = {
  hands: Facts[]
  whens: { when: Runtime.When; matches: string }[]
  auctions: { dealer: Runtime.Seat; calls: string[]; steps: Step[] }[]
  results: { level: number; tricks: number; text: string }[]
}

const cases: Cases = JSON.parse(readFileSync(join(dir, 'conformance.json'), 'utf8'))
const problems: string[] = []
const bySuit = (f: (s: Suit) => number) =>
  Object.fromEntries(R.SUITS.map((s) => [s, f(s)])) as Record<Suit, number>
// JSON with keys in a fixed order, to compare objects built in different orders.
const canon = (v: unknown): string =>
  JSON.stringify(v, (_, x) =>
    x && typeof x === 'object' && !Array.isArray(x)
      ? Object.fromEntries(Object.entries(x).sort(([a], [b]) => (a < b ? -1 : 1)))
      : x,
  )

const hands = cases.hands.map((want, i) => {
  const h = R.handOf(want.cards)
  const got: Facts = {
    cards: want.cards,
    hcp: h.hcp,
    length: h.length,
    aces: h.aces,
    kings: h.kings,
    top: h.top,
    ak: h.ak,
    shortest: R.shortest(h),
    doubletons: R.doubletons(h),
    lengthPoints: R.lengthPoints(h),
    totalPoints: R.totalPoints(h),
    ruleOf20: R.ruleOf20(h),
    shortSuitPoints: bySuit((s) => R.shortSuitPoints(h, s)),
    supportPoints: bySuit((s) => R.supportPoints(h, s)),
    sideAk: bySuit((s) => R.sideAk(h, s)),
  }
  if (canon(got) !== canon(want)) problems.push(`hand ${i}: ${canon(got)}, expected ${canon(want)}`)
  if (R.hcpOf(want.cards) !== want.hcp) problems.push(`hand ${i}: hcpOf ${R.hcpOf(want.cards)}`)
  return h
})

cases.whens.forEach((w, i) => {
  const got = hands.map((h) => (R.matches(h, w.when) ? '1' : '0')).join('')
  if (got !== w.matches) problems.push(`when ${i} ${JSON.stringify(w.when)}: ${got}, expected ${w.matches}`)
})

for (const a of cases.auctions) {
  const calls = a.calls.map(R.parseCall)
  for (const want of a.steps) {
    const auction = { dealer: a.dealer, calls: calls.slice(0, want.calls) }
    const got: Step = {
      calls: want.calls,
      seat: R.nextSeat(auction),
      finished: R.finished(auction),
      legal: R.legalCalls(auction).map(R.segment),
      contract: R.contractOf(auction),
    }
    if (canon(got) !== canon(want)) {
      problems.push(`auction ${a.dealer} ${a.calls.slice(0, want.calls).join('/')}: ${canon(got)}, expected ${canon(want)}`)
    }
  }
  for (const c of calls) {
    if (R.segment(R.parseCall(R.segment(c))) !== R.segment(c)) problems.push(`call ${R.segment(c)}: does not read back`)
  }
}

for (const r of cases.results) {
  const got = R.result({ level: r.level }, r.tricks)
  if (got !== r.text) problems.push(`result ${r.level} with ${r.tricks}: ${got}, expected ${r.text}`)
}

for (const p of problems.slice(0, 20)) console.log(`  ${p}`)
console.log(`${problems.length ? 'FAIL' : 'PASS'}  bid runtime (ts): ${problems.length} mismatch(es)`)
process.exitCode = problems.length ? 1 : 0
