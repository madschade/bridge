// A bidding system (`System`): the call it makes for a hand after an auction,
// the same as the Lean function `Bid.System.bidAfter` (`Bid/Core/Rule.lean`)
// and so as `bidc bid`, and each call it makes there with what it means (the
// children of the auction's node in `bidc build`'s tree). Each system `bidc emit`
// compiles is a subclass holding its decision table (`Bid/Lower/Table.lean`).
//
// In: an auction as `Call`s, North dealing; a hand as thirteen two-letter
// cards, suit first (`SA`, `HT`, `C2`). Out: a `Call`, or null where the system
// has none; and the `CallOption`s after an auction, each with its `When`.
//
//   const sayc = new Sayc()
//   sayc.bid([parseCall('1H'), PASS], ['SA', 'SK', ...])   → { kind: 'bid', level: 1, strain: 'S' }
//   sayc.calls([parseCall('1H'), PASS])                    → [{ call, when, display, ... }, ...]
//   sayc.hasCalls([parseCall('1H'), PASS])                 → true
//
// The Lean definitions are the spec; each part here names the one it follows.
// A set of hand classes is a `Mask`: a bitset over the classes' indices in the
// universe (`HandClass.all`), which is built here in the same order.

import type { Call, Level, Strain, When } from './runtime.ts'

// --- sizes of the game -----------------------------------------------------------

/** Cards in a hand (`handSize`). */
const HAND_SIZE = 13
/** Cards of each rank in the deck (`perRank`). */
const PER_RANK = 4
/** High-card points of the ace, king, queen and jack. */
const ACE_HCP = 4
const KING_HCP = 3
const QUEEN_HCP = 2
const JACK_HCP = 1
/** High-card points in the deck (`Strength.deckHcp`). */
const DECK_HCP = (ACE_HCP + KING_HCP + QUEEN_HCP + JACK_HCP) * PER_RANK
/** HCP of the queens and jacks in the deck (`qjHcp`). */
const QJ_HCP = (QUEEN_HCP + JACK_HCP) * PER_RANK
/** Spot cards in a suit, two to ten (`Strength.spots`). */
const SPOTS = 9
/** The most support points a class can have, plus one (`spValues`). */
const SP_VALUES = 53
/** The highest level a bid names (`maxLevel`). */
const MAX_LEVEL = 7
/** Strains at one level, clubs to notrump. */
const STRAINS = 5
const SUIT_COUNT = 4
const NOTRUMP = 4
/** Bits of a suit's holding (`Held`): ace, king, queen. */
const HELD_ACE = 1
const HELD_KING = 2
const HELD_QUEEN = 4
const HELD_AK = HELD_ACE | HELD_KING
const HELD_TOP = HELD_ACE | HELD_KING | HELD_QUEEN

const SUIT_LETTERS = ['C', 'D', 'H', 'S']
const STRAIN_LETTERS = ['C', 'D', 'H', 'S', 'N']
const SEAT_LETTERS = ['N', 'E', 'S', 'W']
const RANK_LETTERS = '23456789TJQKA'

// --- calls -----------------------------------------------------------------------

/** A call as a number: a bid is its rank, 1C 0 to 7N 34 (`Bid.rank`); then
pass, double and redouble. */
type Code = number
const BIDS = MAX_LEVEL * STRAINS
const PASS: Code = BIDS
const DOUBLE: Code = BIDS + 1
const REDOUBLE: Code = BIDS + 2

function isBid(c: Code): boolean {
  return c < BIDS
}
function levelOf(b: Code): number {
  return Math.floor(b / STRAINS) + 1
}
function strainOf(b: Code): number {
  return b % STRAINS
}
function bidOf(level: number, strain: number): Code {
  return (level - 1) * STRAINS + strain
}
/** Anything but a pass (`Call.acts`). */
function acts(c: Code): boolean {
  return c !== PASS
}
/** A bid or a double (`State.enters`). */
function enters(c: Code): boolean {
  return c !== PASS && c !== REDOUBLE
}
/** The lowest level that scores a game (`Strain.gameLevel`). */
function gameLevel(strain: number): number {
  if (strain === NOTRUMP) return 3
  return strain >= 2 ? 4 : 5
}
function reachesGame(c: Code): boolean {
  return isBid(c) && levelOf(c) >= gameLevel(strainOf(c))
}
function atGameLevel(c: Code): boolean {
  return isBid(c) && levelOf(c) === gameLevel(strainOf(c))
}

/** The call as an auction path writes it: `1H`, `3N`, `P`, `X`, `XX`
(`Call.segment`). */
export function segmentOf(c: Code): string {
  if (c === PASS) return 'P'
  if (c === DOUBLE) return 'X'
  if (c === REDOUBLE) return 'XX'
  return `${levelOf(c)}${STRAIN_LETTERS[strainOf(c)]}`
}

/** The call a segment spells, or null (`callOfSegment`). */
export function callOfSegment(seg: string): Code | null {
  if (seg === 'P') return PASS
  if (seg === 'X') return DOUBLE
  if (seg === 'XX') return REDOUBLE
  if (seg.length !== 2) return null
  const n = seg.charCodeAt(0) - '0'.charCodeAt(0)
  const t = STRAIN_LETTERS.indexOf(seg[1])
  if (t < 0 || n < 1 || n > MAX_LEVEL) return null
  return bidOf(n, t)
}

/** The segments of an auction as `bidc` reads it: `-` or nothing for the
opening position, `1H/P/1S` or `1H-P-1S`, `NT` read as `N`
(`explainSegments`). */
export function segmentsOf(auction: string): string[] {
  const text = auction.trim() === '-' ? '' : auction.trim()
  return text.replaceAll('-', '/').toUpperCase().replaceAll('NT', 'N').split('/').filter((x) => x !== '')
}

// --- seats -----------------------------------------------------------------------

/** North 0, East 1, South 2, West 3; sides North-South 0, East-West 1. */
type Seat = number
type Side = number
const NORTH: Seat = 0
function lho(s: Seat): Seat {
  return (s + 1) % 4
}
function partnerOf(s: Seat): Seat {
  return (s + 2) % 4
}
function rho(s: Seat): Seat {
  return (s + 3) % 4
}
function sideOf(s: Seat): Side {
  return s % 2
}

// --- the universe of hand classes (`Bid/Hands/Universe.lean`) --------------------

/** A hand's honours: HCP, aces and kings (`Strength`). */
interface Strength {
  hcp: number
  aces: number
  kings: number
}

/** A strength's place in index order: by HCP, then aces, then kings. */
function strengthIndex(s: Strength): number {
  return (s.hcp * (PER_RANK + 1) + s.aces) * (PER_RANK + 1) + s.kings
}
function strengthOfIndex(i: number): Strength {
  const k = PER_RANK + 1
  return { hcp: Math.floor(i / (k * k)), aces: Math.floor(i / k) % k, kings: i % k }
}
const STRENGTH_INDICES = (DECK_HCP + 1) * (PER_RANK + 1) * (PER_RANK + 1)

/** What one honour is: its HCP, whether an ace or a king, and its bit in a
holding (the jack has none). */
interface Honour {
  hcp: number
  ace: number
  king: number
  held: number
}
const HONOURS: Honour[] = [
  { hcp: ACE_HCP, ace: 1, king: 0, held: HELD_ACE },
  { hcp: KING_HCP, ace: 0, king: 1, held: HELD_KING },
  { hcp: QUEEN_HCP, ace: 0, king: 0, held: HELD_QUEEN },
  { hcp: JACK_HCP, ace: 0, king: 0, held: 0 },
]

/** One way the honours of a suit can fall: what they come to and which of
the ace, king and queen they are (`suitOptions`). */
interface SuitOption {
  strength: Strength
  held: number
}

/** The ways the honours of a suit of `n` cards can fall, without repeats. */
function suitOptions(n: number): SuitOption[] {
  const out: SuitOption[] = []
  const seen = new Set<string>()
  for (let set = 0; set < 1 << HONOURS.length; set++) {
    let count = 0
    const s: Strength = { hcp: 0, aces: 0, kings: 0 }
    let held = 0
    for (let j = 0; j < HONOURS.length; j++) {
      if (set & (1 << j)) {
        count++
        s.hcp += HONOURS[j].hcp
        s.aces += HONOURS[j].ace
        s.kings += HONOURS[j].king
        held |= HONOURS[j].held
      }
    }
    if (count > n || n - count > SPOTS) continue
    const key = `${strengthIndex(s)}:${held}`
    if (seen.has(key)) continue
    seen.add(key)
    out.push({ strength: s, held })
  }
  return out
}

const SUIT_OPTIONS: SuitOption[][] = Array.from({ length: HAND_SIZE + 1 }, (_, n) => suitOptions(n))

/** The universe: each class's shape, HCP, aces and kings, at its index. */
interface Universe {
  size: number
  length: Uint8Array[]
  hcp: Uint8Array
  aces: Uint8Array
  kings: Uint8Array
  /** The index of each class, by `classKey`. */
  index: Map<number, number>
}

/** A number naming a class by its shape and strength. */
function classKey(c: number, d: number, h: number, hcp: number, aces: number, kings: number): number {
  return ((((c * (HAND_SIZE + 1) + d) * (HAND_SIZE + 1) + h) * (DECK_HCP + 1) + hcp) * (PER_RANK + 1) + aces) *
    (PER_RANK + 1) + kings
}

/** Every hand class in `HandClass.all` order: by shape (clubs, then diamonds,
then hearts ascending), then by strength in index order. */
function buildUniverse(): Universe {
  const shapes: number[][] = []
  for (let c = 0; c <= HAND_SIZE; c++)
    for (let d = 0; d <= HAND_SIZE - c; d++)
      for (let h = 0; h <= HAND_SIZE - c - d; h++) shapes.push([c, d, h, HAND_SIZE - c - d - h])
  const rows: number[][] = []
  for (const shape of shapes) {
    let acc = new Uint8Array(STRENGTH_INDICES)
    acc[0] = 1
    for (const n of shape) {
      const next = new Uint8Array(STRENGTH_INDICES)
      for (let i = 0; i < STRENGTH_INDICES; i++) {
        if (!acc[i]) continue
        const x = strengthOfIndex(i)
        for (const o of SUIT_OPTIONS[n]) {
          next[strengthIndex({ hcp: x.hcp + o.strength.hcp, aces: x.aces + o.strength.aces, kings: x.kings + o.strength.kings })] = 1
        }
      }
      acc = next
    }
    for (let i = 0; i < STRENGTH_INDICES; i++) {
      if (!acc[i]) continue
      const s = strengthOfIndex(i)
      rows.push([shape[0], shape[1], shape[2], shape[3], s.hcp, s.aces, s.kings])
    }
  }
  const size = rows.length
  const length = Array.from({ length: SUIT_COUNT }, () => new Uint8Array(size))
  const hcp = new Uint8Array(size)
  const aces = new Uint8Array(size)
  const kings = new Uint8Array(size)
  const index = new Map<number, number>()
  rows.forEach((r, i) => {
    for (let t = 0; t < SUIT_COUNT; t++) length[t][i] = r[t]
    hcp[i] = r[4]
    aces[i] = r[5]
    kings[i] = r[6]
    index.set(classKey(r[0], r[1], r[2], r[4], r[5], r[6]), i)
  })
  return { size, length, hcp, aces, kings, index }
}

/** How many classes Lean's universe holds (`HandClass.all_size`). */
const LEAN_CLASSES = 93692

const U = buildUniverse()
const N_CLASSES = U.size
if (N_CLASSES !== LEAN_CLASSES) throw new Error(`the universe has ${N_CLASSES} classes, not ${LEAN_CLASSES}`)

// --- metrics (`Bid/Hands/Class.lean`, `Metric.lean`) ------------------------------

/** A metric as a number: hcp, total points, support points with each suit as
trump, the rule of 20, each suit's length, shortness, doubletons, aces,
kings, queens and jacks. */
type Metric = number
const M_HCP = 0
const M_TOTAL = 1
const M_SP = 2
const M_R20 = 6
const M_LENGTH = 7
const M_SHORTNESS = 11
const M_DOUBLETONS = 12
const M_ACES = 13
const M_KINGS = 14
const M_QJ = 15
const METRICS = 16

/** What a short side suit is worth to a dummy with `trumps` trumps. */
function shortness(trumps: number, n: number): number {
  if (n === 0) return trumps >= 4 ? 5 : 3
  if (n === 1) return trumps >= 4 ? 3 : 2
  if (n === 2) return 1
  return 0
}

/** The metric of class `i`, from its shape and strength. */
function measure(m: Metric, i: number): number {
  const ls = [U.length[0][i], U.length[1][i], U.length[2][i], U.length[3][i]]
  const hcp = U.hcp[i]
  if (m === M_HCP) return hcp
  if (m === M_TOTAL) return hcp + ls.reduce((a, n) => a + Math.max(0, n - 4), 0)
  if (m >= M_SP && m < M_SP + SUIT_COUNT) {
    const trumps = ls[m - M_SP]
    return hcp + (trumps <= 2 ? 0 : ls.reduce((a, n) => a + shortness(trumps, n), 0))
  }
  if (m === M_R20) {
    let a = 0
    let b = 0
    for (const x of ls) {
      if (x >= a) {
        b = a
        a = x
      } else if (x >= b) b = x
    }
    return hcp + a + b
  }
  if (m >= M_LENGTH && m < M_LENGTH + SUIT_COUNT) return ls[m - M_LENGTH]
  if (m === M_SHORTNESS) return Math.min(HAND_SIZE, ...ls)
  if (m === M_DOUBLETONS) return ls.filter((n) => n === 2).length
  if (m === M_ACES) return U.aces[i]
  if (m === M_KINGS) return U.kings[i]
  return Math.max(0, hcp - ACE_HCP * U.aces[i] - KING_HCP * U.kings[i])
}

const columns: (Uint8Array | null)[] = new Array(METRICS).fill(null)

/** The value of metric `m` for every class, built the first time it is read. */
function column(m: Metric): Uint8Array {
  let col = columns[m]
  if (!col) {
    col = new Uint8Array(N_CLASSES)
    for (let i = 0; i < N_CLASSES; i++) col[i] = measure(m, i)
    columns[m] = col
  }
  return col
}

function parseSuit(j: unknown): number {
  const t = SUIT_LETTERS.indexOf(j as string)
  if (t < 0) throw new Error(`not a suit: ${JSON.stringify(j)}`)
  return t
}
function parseStrain(j: unknown): number {
  const t = STRAIN_LETTERS.indexOf(j as string)
  if (t < 0) throw new Error(`not a strain: ${JSON.stringify(j)}`)
  return t
}

const SIMPLE_METRICS: Record<string, Metric> = {
  hcp: M_HCP, totalPoints: M_TOTAL, ruleOf20: M_R20, shortness: M_SHORTNESS,
  doubletons: M_DOUBLETONS, aces: M_ACES, kings: M_KINGS, queensJacks: M_QJ,
}

function parseMetric(j: unknown): Metric {
  if (typeof j === 'string' && j in SIMPLE_METRICS) return SIMPLE_METRICS[j]
  if (Array.isArray(j) && j[0] === 'supportPoints') return M_SP + parseSuit(j[1])
  if (Array.isArray(j) && j[0] === 'length') return M_LENGTH + parseSuit(j[1])
  throw new Error(`not a metric: ${JSON.stringify(j)}`)
}

// --- masks (`Bid/Hands/Mask.lean`) ------------------------------------------------

/** A set of hand classes: bit `i` for class `i`. */
type Mask = Uint32Array
const WORD_BITS = 32
const WORDS = Math.ceil(N_CLASSES / WORD_BITS)

function emptyMask(): Mask {
  return new Uint32Array(WORDS)
}
const FULL: Mask = (() => {
  const m = emptyMask()
  for (let i = 0; i < N_CLASSES; i++) m[i >>> 5] |= 1 << (i & 31)
  return m
})()

function testBit(m: Mask, i: number): boolean {
  return (m[i >>> 5] & (1 << (i & 31))) !== 0
}
function setBit(m: Mask, i: number): void {
  m[i >>> 5] |= 1 << (i & 31)
}
function and(a: Mask, b: Mask): Mask {
  const m = emptyMask()
  for (let w = 0; w < WORDS; w++) m[w] = a[w] & b[w]
  return m
}
function or(a: Mask, b: Mask): Mask {
  const m = emptyMask()
  for (let w = 0; w < WORDS; w++) m[w] = a[w] | b[w]
  return m
}
function andNot(a: Mask, b: Mask): Mask {
  const m = emptyMask()
  for (let w = 0; w < WORDS; w++) m[w] = a[w] & ~b[w]
  return m
}
function isEmpty(m: Mask): boolean {
  for (let w = 0; w < WORDS; w++) if (m[w] !== 0) return false
  return true
}
function intersects(a: Mask, b: Mask): boolean {
  for (let w = 0; w < WORDS; w++) if ((a[w] & b[w]) !== 0) return true
  return false
}
/** Calls `f` with each class in `m`, in order. */
function forEachMember(m: Mask, f: (i: number) => void): void {
  for (let w = 0; w < WORDS; w++) {
    let x = m[w]
    while (x !== 0) {
      const b = 31 - Math.clz32(x & -x)
      f(w * WORD_BITS + b)
      x &= x - 1
    }
  }
}
/** The classes that pass `test`. */
function maskWhere(test: (i: number) => boolean): Mask {
  const m = emptyMask()
  for (let i = 0; i < N_CLASSES; i++) if (test(i)) m[i >>> 5] |= 1 << (i & 31)
  return m
}

const spreads = new WeakMap<Mask, ([number, number] | null | undefined)[]>()

/** The least and greatest value of a metric over the classes in a mask; null
for an empty mask (`Mask.spread`). Kept for each mask, which no one changes
once made. */
function spread(m: Mask, metric: Metric): [number, number] | null {
  let known = spreads.get(m)
  if (!known) spreads.set(m, (known = new Array(METRICS)))
  const had = known[metric]
  if (had !== undefined) return had
  const col = column(metric)
  let lo = Infinity
  let hi = -Infinity
  for (let w = 0; w < WORDS; w++) {
    let x = m[w]
    while (x !== 0) {
      const v = col[w * WORD_BITS + 31 - Math.clz32(x & -x)]
      if (v < lo) lo = v
      if (v > hi) hi = v
      x &= x - 1
    }
  }
  const out: [number, number] | null = lo === Infinity ? null : [lo, hi]
  known[metric] = out
  return out
}

// --- constraints (`Bid/Hands/Constraint.lean`) ------------------------------------

/** A closed interval with optional ends. */
interface Range {
  min: number | null
  max: number | null
}

function contains(r: Range, v: number): boolean {
  return (r.min === null || r.min <= v) && (r.max === null || v <= r.max)
}

interface Bound {
  metric: Metric
  range: Range
}

interface Longer {
  longer: number
  shorter: number
  orEqual: boolean
}

/** A metric of where a hand's honours are: the ace, king and queen of a
suit, its ace and king, or the aces and kings outside the trump suit. */
type PlacedKind = 'top' | 'ak' | 'sideAk'
interface Placed {
  kind: PlacedKind
  suit: number
}

interface PlacedBound {
  placed: Placed
  range: Range
}

interface Term {
  bounds: Bound[]
  longer: Longer[]
  placed: PlacedBound[]
  notes: string[]
}

interface Constraint {
  terms: Term[]
}

const ANY: Constraint = { terms: [{ bounds: [], longer: [], placed: [], notes: [] }] }
const NEVER: Constraint = { terms: [] }

function parseRange(j: any): Range {
  return { min: j.min, max: j.max }
}

function parseTerm(j: any): Term {
  return {
    bounds: j.bounds.map((b: any) => ({ metric: parseMetric(b.metric), range: parseRange(b.range) })),
    longer: j.longer.map((l: any) => ({ longer: parseSuit(l.longer), shorter: parseSuit(l.shorter), orEqual: l.orEqual })),
    placed: j.placed.map(([p, r]: any) => ({ placed: { kind: p[0] as PlacedKind, suit: parseSuit(p[1]) }, range: parseRange(r) })),
    notes: j.notes,
  }
}

function parseConstraint(j: any): Constraint {
  return { terms: j.map(parseTerm) }
}

function conjoinTerms(a: Term, b: Term): Term {
  return {
    bounds: a.bounds.concat(b.bounds),
    longer: a.longer.concat(b.longer),
    placed: a.placed.concat(b.placed),
    notes: a.notes.concat(b.notes),
  }
}
function conjoin(a: Constraint, b: Constraint): Constraint {
  return { terms: a.terms.flatMap((x) => b.terms.map((y) => conjoinTerms(x, y))) }
}
function disjoin(a: Constraint, b: Constraint): Constraint {
  return { terms: a.terms.concat(b.terms) }
}
function hasPlaced(k: Constraint): boolean {
  return k.terms.some((t) => t.placed.length > 0)
}

/** A placement: what each suit holds of the ace, king and queen, clubs first. */
type Placement = number[]
const DEFAULT_PLACEMENT: Placement = [0, 0, 0, 0]

function popcount(x: number): number {
  let n = 0
  for (; x; x &= x - 1) n++
  return n
}

/** The count a placed metric reads off a placement (`Placed.count`). */
function placedCount(p: Placed, at: Placement): number {
  if (p.kind === 'top') return popcount(at[p.suit] & HELD_TOP)
  if (p.kind === 'ak') return popcount(at[p.suit] & HELD_AK)
  let n = 0
  for (let t = 0; t < SUIT_COUNT; t++) if (t !== p.suit) n += popcount(at[t] & HELD_AK)
  return n
}

/** Does class `i` meet the term's bounds and suit comparisons (`Term.holds`)? */
function termHolds(t: Term, i: number): boolean {
  for (const b of t.bounds) if (!contains(b.range, column(b.metric)[i])) return false
  for (const l of t.longer) {
    const a = U.length[l.longer][i]
    const b = U.length[l.shorter][i]
    if (l.orEqual ? a < b : a <= b) return false
  }
  return true
}

/** Does class `i` with its honours at `p` meet the term (`Term.holdsAt`)? */
function termHoldsAt(t: Term, i: number, p: Placement): boolean {
  if (!termHolds(t, i)) return false
  for (const pb of t.placed) if (!contains(pb.range, placedCount(pb.placed, p))) return false
  return true
}

function holdsAt(k: Constraint, i: number, p: Placement): boolean {
  for (const t of k.terms) if (termHoldsAt(t, i, p)) return true
  return false
}

const boundMasks = new Map<string, Mask>()
const termMasks = new Map<string, Mask>()
const constraintMasks = new WeakMap<Constraint, Mask>()
const defaultMasks = new WeakMap<Constraint, Mask>()

function rangeKey(r: Range): string {
  return `${r.min ?? ''}~${r.max ?? ''}`
}

function boundMask(b: Bound): Mask {
  const key = `${b.metric}:${rangeKey(b.range)}`
  let m = boundMasks.get(key)
  if (!m) {
    const col = column(b.metric)
    m = maskWhere((i) => contains(b.range, col[i]))
    boundMasks.set(key, m)
  }
  return m
}

function longerMask(l: Longer): Mask {
  const key = `L${l.longer}${l.shorter}${l.orEqual ? '=' : ''}`
  let m = boundMasks.get(key)
  if (!m) {
    const a = U.length[l.longer]
    const b = U.length[l.shorter]
    m = maskWhere((i) => (l.orEqual ? a[i] >= b[i] : a[i] > b[i]))
    boundMasks.set(key, m)
  }
  return m
}

/** The classes that meet a term's bounds and suit comparisons, leaving out its
bounds on where honours are (`Term.fastMask`). */
function termMask(t: Term): Mask {
  const key = t.bounds.map((b) => `${b.metric}:${rangeKey(b.range)}`).join(',') + '|' +
    t.longer.map((l) => `${l.longer}${l.shorter}${l.orEqual ? '=' : ''}`).join(',')
  let m = termMasks.get(key)
  if (!m) {
    m = FULL
    for (const b of t.bounds) m = and(m, boundMask(b))
    for (const l of t.longer) m = and(m, longerMask(l))
    termMasks.set(key, m)
  }
  return m
}

/** The classes some term of `k` holds for, leaving out bounds on where honours
are (`Constraint.fastMask`). */
function fastMask(k: Constraint): Mask {
  let m = constraintMasks.get(k)
  if (!m) {
    m = emptyMask()
    for (const t of k.terms) m = or(m, termMask(t))
    constraintMasks.set(k, m)
  }
  return m
}

/** The classes that meet `k` with their honours at the default placement,
where every placed count is zero. */
function defaultMask(k: Constraint): Mask {
  let m = defaultMasks.get(k)
  if (!m) {
    m = emptyMask()
    for (const t of k.terms) {
      if (t.placed.every((pb) => contains(pb.range, 0))) m = or(m, termMask(t))
    }
    defaultMasks.set(k, m)
  }
  return m
}

/** The classes some term of `k` that bounds where honours are holds for. */
function placedMask(k: Constraint): Mask {
  let m = emptyMask()
  for (const t of k.terms) if (t.placed.length > 0) m = or(m, termMask(t))
  return m
}

// --- placements (`Bid/Hands/Placement.lean`) --------------------------------------

/** For each shape, its placements by strength index, each as a code: four
holdings of three bits, clubs lowest. Ace and king are told apart by no placed
metric, so a suit with one of them holds the ace: the placements kept are one
for each set of counts the placed metrics read. */
const placementsByShape = new Map<number, Map<number, number[]>>()
const HELD_BITS = 3

function reduceHeld(held: number): number {
  const ak = popcount(held & HELD_AK)
  return (ak === 0 ? 0 : ak === 1 ? HELD_ACE : HELD_AK) | (held & HELD_QUEEN)
}

function shapePlacements(i: number): Map<number, number[]> {
  const shape = [U.length[0][i], U.length[1][i], U.length[2][i], U.length[3][i]]
  const key = ((shape[0] * (HAND_SIZE + 1) + shape[1]) * (HAND_SIZE + 1) + shape[2])
  let byStrength = placementsByShape.get(key)
  if (byStrength) return byStrength
  let acc = new Map<number, Set<number>>([[0, new Set([0])]])
  shape.forEach((n, suit) => {
    const next = new Map<number, Set<number>>()
    for (const [si, codes] of acc) {
      const s = strengthOfIndex(si)
      for (const o of SUIT_OPTIONS[n]) {
        const ti = strengthIndex({ hcp: s.hcp + o.strength.hcp, aces: s.aces + o.strength.aces, kings: s.kings + o.strength.kings })
        let set = next.get(ti)
        if (!set) next.set(ti, (set = new Set()))
        const bits = reduceHeld(o.held) << (HELD_BITS * suit)
        for (const c of codes) set.add(c | bits)
      }
    }
    acc = next
  })
  byStrength = new Map()
  for (const [si, codes] of acc) byStrength.set(si, [...codes])
  placementsByShape.set(key, byStrength)
  return byStrength
}

function placementOfCode(code: number): Placement {
  const mask = (1 << HELD_BITS) - 1
  return [code & mask, (code >> HELD_BITS) & mask, (code >> (2 * HELD_BITS)) & mask, (code >> (3 * HELD_BITS)) & mask]
}

/** A placement of class `i` for each set of placed counts its placements
have (`placements`, less those no placed metric tells apart). */
function placementsOf(i: number): Placement[] {
  const codes = shapePlacements(i).get(strengthIndex({ hcp: U.hcp[i], aces: U.aces[i], kings: U.kings[i] })) ?? []
  return codes.map(placementOfCode)
}

// --- what a set of hands holds (`Bid/Hands/Bounds.lean`) --------------------------

interface Spread {
  lo: number
  hi: number
  mid: number
}

interface QjFloor {
  aces: number
  kings: number
  qj: number
}

interface Bounds {
  hcp: Spread
  minLength: number[]
  sp: Spread[]
  qjFloors: QjFloor[]
}

const DEFAULT_BOUNDS: Bounds = {
  hcp: { lo: 0, hi: 0, mid: 0 },
  minLength: [0, 0, 0, 0],
  sp: [0, 1, 2, 3].map(() => ({ lo: 0, hi: 0, mid: 0 })),
  qjFloors: [],
}

/** The spread of values counted in `counts`; null when it counts none
(`Spread.ofCounts`). */
function spreadOfCounts(counts: number[]): Spread | null {
  let lo = -1
  let hi = -1
  let total = 0
  counts.forEach((n, v) => {
    if (n > 0) {
      if (lo < 0) lo = v
      hi = v
      total += n
    }
  })
  if (lo < 0) return null
  let seen = 0
  let mid = counts.length - 1
  for (let v = 0; v < counts.length; v++) {
    seen += counts[v]
    if (2 * seen >= total) {
      mid = v
      break
    }
  }
  return { lo, hi, mid }
}

/** The bounds of a mask; null for an empty one (`Mask.bounds`). */
function boundsOf(m: Mask): Bounds | null {
  const k = PER_RANK + 1
  const hcpCounts = new Array(DECK_HCP + 1).fill(0)
  const spCounts = [0, 1, 2, 3].map(() => new Array(SP_VALUES).fill(0))
  const minLength: (number | null)[] = [null, null, null, null]
  const qj: (number | null)[] = new Array(k * k).fill(null)
  const hcpCol = column(M_HCP)
  const spCols = [0, 1, 2, 3].map((t) => column(M_SP + t))
  const qjCol = column(M_QJ)
  forEachMember(m, (i) => {
    if (hcpCol[i] < hcpCounts.length) hcpCounts[hcpCol[i]]++
    for (let t = 0; t < SUIT_COUNT; t++) {
      const v = spCols[t][i]
      if (v < SP_VALUES) spCounts[t][v]++
      const l = U.length[t][i]
      const o = minLength[t]
      minLength[t] = o === null ? l : Math.min(o, l)
    }
    const at = U.aces[i] * k + U.kings[i]
    const o = qj[at]
    qj[at] = o === null ? qjCol[i] : Math.min(o, qjCol[i])
  })
  const hcp = spreadOfCounts(hcpCounts)
  if (!hcp) return null
  const floors: QjFloor[] = []
  for (let a = 0; a < k; a++)
    for (let kk = 0; kk < k; kk++) {
      const v = qj[a * k + kk]
      if (v !== null) floors.push({ aces: a, kings: kk, qj: v })
    }
  return {
    hcp,
    minLength: minLength.map((x) => x ?? 0),
    sp: spCounts.map((c) => spreadOfCounts(c) ?? { lo: 0, hi: 0, mid: 0 }),
    qjFloors: floors,
  }
}

// --- partnership totals (`Bid/Hands/Team.lean`) -----------------------------------

type Reading = 'least' | 'most' | 'middle'

type Total =
  | { kind: 'length'; suit: number }
  | { kind: 'hcp'; reading: Reading }
  | { kind: 'sp'; trump: number; reading: Reading }
  | { kind: 'aces' }
  | { kind: 'kings' }

function readSpread(r: Reading, s: Spread): number {
  return r === 'least' ? s.lo : r === 'most' ? s.hi : s.mid
}

/** Both ends moved by `d`; a floor at or below zero is no floor (`Range.shift`). */
function shift(r: Range, d: number): Range {
  return {
    min: r.min === null ? null : r.min + d <= 0 ? null : r.min + d,
    max: r.max === null ? null : r.max + d,
  }
}

/** `metric` within `want` once partner's `known` share is taken off
(`Team.less`). */
function less(metric: Metric, want: Range, known: number): Constraint {
  const r = shift(want, -known)
  if (r.min === null && r.max === null) return ANY
  return { terms: [{ bounds: [{ metric, range: r }], longer: [], placed: [], notes: [] }] }
}

/** A range of counts or HCP, its floor dropped at zero (`Team.openRange`). */
function openRange(lo: number, hi: number): Range {
  return { min: lo === 0 ? null : lo, max: hi }
}

/** Consecutive counts as ranges, open at none and at all four (`Team.runs`). */
function runs(counts: number[]): Range[] {
  const spans: [number, number][] = []
  for (const n of counts) {
    const last = spans[spans.length - 1]
    if (last && last[1] + 1 === n) last[1] = n
    else spans.push([n, n])
  }
  return spans.map(([lo, hi]) =>
    lo === hi ? { min: lo, max: hi } : { min: lo === 0 ? null : lo, max: hi === PER_RANK ? null : hi })
}

/** Does the partnership's count land in `want`, whichever holding partner can
have; null when partner can hold nothing opposite it (`Team.verdict`). */
function verdict(p: Bounds, countsAces: boolean, want: Range, aces: number, kings: number, qj: number): boolean | null {
  let any = false
  let all = true
  for (const f of p.qjFloors) {
    if (aces + f.aces <= PER_RANK && kings + f.kings <= PER_RANK && qj + f.qj <= QJ_HCP) {
      any = true
      if (!contains(want, countsAces ? aces + f.aces : kings + f.kings)) all = false
    }
  }
  return any ? all : null
}

function plainTerm(bounds: Bound[]): Term {
  return { bounds, longer: [], placed: [], notes: [] }
}

function rangeEq(a: Range | null, b: Range | null): boolean {
  if (a === null || b === null) return a === b
  return a.min === b.min && a.max === b.max
}

/** `team-aces` (`countsAces`) or `team-kings` as a constraint on this hand
(`Team.count`). */
function teamCount(p: Bounds, countsAces: boolean, want: Range): Constraint {
  const which = countsAces ? M_ACES : M_KINGS
  const other = countsAces ? M_KINGS : M_ACES
  const split = (own: number, oth: number): [number, number] => (countsAces ? [own, oth] : [oth, own])
  const hcpOf = (own: number, oth: number, qj: number): number => {
    const [a, k] = split(own, oth)
    return ACE_HCP * a + KING_HCP * k + qj
  }
  const exactly = (m: Metric, n: number): Bound => ({ metric: m, range: { min: n, max: n } })
  const counts = Array.from({ length: PER_RANK + 1 }, (_, i) => i)
  const qjs = Array.from({ length: QJ_HCP + 1 }, (_, i) => i)
  const pure: number[] = []
  const never: number[] = []
  const splitTerms: Term[] = []
  for (const own of counts) {
    const yes: [number, number][] = []
    const no: [number, number][] = []
    for (const oth of counts)
      for (const qj of qjs) {
        const [a, k] = split(own, oth)
        const v = verdict(p, countsAces, want, a, k, qj)
        if (v === true) yes.push([oth, qj])
        else if (v === false) no.push([oth, qj])
      }
    if (yes.length === 0 && no.length === 0) never.push(own)
    else if (no.length === 0) pure.push(own)
    else if (yes.length === 0) continue
    else {
      const yh = yes.map(([oth, qj]) => hcpOf(own, oth, qj))
      const lo = Math.min(...yh)
      const hi = Math.max(...yh)
      if (!no.some(([oth, qj]) => lo <= hcpOf(own, oth, qj) && hcpOf(own, oth, qj) <= hi)) {
        splitTerms.push(plainTerm([{ metric: M_HCP, range: openRange(lo, hi) }, exactly(which, own)]))
      } else {
        const byHcp: [Range | null, number[]][] = []
        const extra: Term[] = []
        const add = (key: Range | null, oth: number): void => {
          const found = byHcp.find((e) => rangeEq(e[0], key))
          if (found) found[1].push(oth)
          else byHcp.push([key, [oth]])
        }
        for (const oth of counts) {
          const [a, k] = split(own, oth)
          const y = qjs.filter((qj) => verdict(p, countsAces, want, a, k, qj) === true).map((qj) => hcpOf(own, oth, qj))
          const n = qjs.filter((qj) => verdict(p, countsAces, want, a, k, qj) === false).map((qj) => hcpOf(own, oth, qj))
          if (y.length === 0) continue
          if (n.length === 0) add(null, oth)
          else {
            const ylo = Math.min(...y)
            const yhi = Math.max(...y)
            if (!n.some((h) => ylo <= h && h <= yhi)) add(openRange(ylo, yhi), oth)
            else for (const h of y) extra.push(plainTerm([{ metric: M_HCP, range: { min: h, max: h } }, exactly(which, own), exactly(other, oth)]))
          }
        }
        const grouped = byHcp.flatMap(([rng, others]) => runs(others).map((run) =>
          rng === null
            ? plainTerm([exactly(which, own), { metric: other, range: run }])
            : plainTerm([{ metric: M_HCP, range: rng }, exactly(which, own), { metric: other, range: run }])))
        splitTerms.push(...extra, ...grouped)
      }
    }
  }
  const up = [...pure]
  for (const n of never) if (n > 0 && up.includes(n - 1)) up.push(n)
  for (const n of [...never].reverse()) if (up.includes(n + 1)) up.push(n)
  const sorted = counts.filter((n) => up.includes(n))
  const terms = runs(sorted).map((r) => plainTerm([{ metric: which, range: r }])).concat(splitTerms)
  return terms.length === 0 ? NEVER : { terms }
}

/** A partnership total as a constraint on this hand, against partner's bounds
(`Team.resolve`). */
function resolveTotal(p: Bounds, want: Range, t: Total): Constraint {
  switch (t.kind) {
    case 'length':
      return less(M_LENGTH + t.suit, want, p.minLength[t.suit])
    case 'hcp':
      return less(M_HCP, want, readSpread(t.reading, p.hcp))
    case 'sp': {
      const sp = p.sp[t.trump]
      const s = p.hcp.hi - p.hcp.lo < sp.hi - sp.lo ? p.hcp : sp
      return less(M_SP + t.trump, want, readSpread(t.reading, s))
    }
    case 'aces':
      return teamCount(p, true, want)
    case 'kings':
      return teamCount(p, false, want)
  }
}

// --- needs (`Needs`, `Needs.resolve`) ----------------------------------------------

type Needs =
  | { kind: 'plain'; c: Constraint }
  | { kind: 'total'; total: Total; want: Range }
  | { kind: 'and' | 'or'; a: Needs; b: Needs; hasTotal: boolean; resolved: Constraint | null }

function parseTotal(j: any): Total {
  if (j === 'aces') return { kind: 'aces' }
  if (j === 'kings') return { kind: 'kings' }
  if (j[0] === 'length') return { kind: 'length', suit: parseSuit(j[1]) }
  if (j[0] === 'hcp') return { kind: 'hcp', reading: j[1] }
  if (j[0] === 'sp') return { kind: 'sp', trump: parseSuit(j[1]), reading: j[2] }
  throw new Error(`not a total: ${JSON.stringify(j)}`)
}

function needsHasTotal(n: Needs): boolean {
  return n.kind === 'total' || ((n.kind === 'and' || n.kind === 'or') && n.hasTotal)
}

function parseNeeds(j: any): Needs {
  switch (j[0]) {
    case 'plain':
      return { kind: 'plain', c: parseConstraint(j[1]) }
    case 'total':
      return { kind: 'total', total: parseTotal(j[1]), want: parseRange(j[2]) }
    case 'and':
    case 'or': {
      const a = parseNeeds(j[1])
      const b = parseNeeds(j[2])
      return { kind: j[0], a, b, hasTotal: needsHasTotal(a) || needsHasTotal(b), resolved: null }
    }
  }
  throw new Error(`not needs: ${JSON.stringify(j)}`)
}

/** The constraint `n` is, each total resolved against partner's bounds, which
are read only if `n` has a total. One with no total is resolved once. */
function resolveNeeds(n: Needs, partner: () => Bounds): Constraint {
  switch (n.kind) {
    case 'plain':
      return n.c
    case 'total':
      return resolveTotal(partner(), n.want, n.total)
    default: {
      if (n.resolved) return n.resolved
      const a = resolveNeeds(n.a, partner)
      const b = resolveNeeds(n.b, partner)
      const k = n.kind === 'and' ? conjoin(a, b) : disjoin(a, b)
      if (!n.hasTotal) n.resolved = k
      return k
    }
  }
}

/** A value for no agreed suit and for each suit: index 0 for none, 1 + suit. */
type ByFit<T> = T[]

function parseByFit<T>(j: any, read: (x: any) => T): ByFit<T> {
  if ('any' in j) {
    const v = read(j.any)
    return [v, v, v, v, v]
  }
  return [read(j.none), read(j.C), read(j.D), read(j.H), read(j.S)]
}

function fitIndex(fit: number | null): number {
  return fit === null ? 0 : fit + 1
}

// --- the state of an auction (`Bid/Core/State.lean`, `Force.lean`) ---------------

type Force = 'none' | 'invitational' | 'forcing' | 'gameForcing' | 'signoff' | 'asking'
type Doubled = 'undoubled' | 'doubled' | 'redoubled'

/** The force a call leaves its own side under (`Force.carry`). */
function carry(standing: Force, call: Code, stated: Force, asks: boolean): Force {
  const yields = stated === 'none' || stated === 'invitational' || stated === 'forcing'
  const f: Force = standing === 'gameForcing' && !reachesGame(call) && !asks && yields ? 'gameForcing' : stated
  if (f === 'gameForcing' && reachesGame(call)) return 'none'
  if (f === 'forcing' && !asks && reachesGame(call)) return 'none'
  if (f === 'invitational' && atGameLevel(call)) return 'none'
  return f
}

/** What a call does besides being made (`Effects`). */
interface Effects {
  shows: Mask
  force: Force
  asking: string | null
  agree: number | null
  showsSuit: number | null
  sets: string[]
  tag: string
}

function plainEffects(shows: Mask): Effects {
  return { shows, force: 'none', asking: null, agree: null, showsSuit: null, sets: [], tag: '' }
}

interface TaggedBid {
  bid: Code
  tag: string
}

interface SeatFacts {
  shown: Mask
  calls: number
  acted: boolean
  lastCall: Code | null
  lastBid: TaggedBid | null
  sinceOpening: number
  sincePartnerEntered: number | null
  competed: number
  partnerActedSince: boolean
  partnerBidSince: boolean
  partnerBidSinceCall: boolean
  ranFromDouble: boolean
}

interface SideFacts {
  fit: number | null
  suits: number[]
  force: Force
  asking: string | null
  lastBid: Code | null
  firstActor: Seat | null
}

interface Opening {
  seat: Seat
  bid: Code
  tag: string
}

interface Standing {
  bid: Code
  seat: Seat
}

interface Action {
  seat: Seat
  call: Code
}

interface State {
  seat: Seat
  seats: SeatFacts[]
  sides: SideFacts[]
  opening: Opening | null
  standing: Standing | null
  doubled: Doubled
  trailingPasses: number
  depth: number
  lastActions: Action[]
  flags: string[]
  leadingPasses: number
}

function startSeat(): SeatFacts {
  return {
    shown: FULL, calls: 0, acted: false, lastCall: null, lastBid: null, sinceOpening: 0,
    sincePartnerEntered: null, competed: 0, partnerActedSince: false, partnerBidSince: false,
    partnerBidSinceCall: false, ranFromDouble: false,
  }
}

function startSide(): SideFacts {
  return { fit: null, suits: [], force: 'none', asking: null, lastBid: null, firstActor: null }
}

/** The state before the first call, `dealer` to call (`State.start`). */
function start(dealer: Seat): State {
  return {
    seat: dealer, seats: [0, 1, 2, 3].map(startSeat), sides: [startSide(), startSide()],
    opening: null, standing: null, doubled: 'undoubled', trailingPasses: 0, depth: 0,
    lastActions: [], flags: [], leadingPasses: 0,
  }
}

/** Was a bid by `seat` just now a run from a double (`State.runsFromDouble`)? */
function runsFromDouble(s: State, seat: Seat): boolean {
  const [d, b] = s.lastActions
  return d !== undefined && b !== undefined && d.call === DOUBLE && isBid(b.call) &&
    sideOf(d.seat) !== sideOf(seat) && sideOf(b.seat) === sideOf(seat)
}

/** The state after the seat to call makes `call` with effects `e` (`State.step`). */
function step(s: State, call: Code, e: Effects): State {
  const seat = s.seat
  const side = sideOf(seat)
  const theirFirst = s.sides[1 - side].firstActor !== null
  const f = s.seats[seat]
  const caller: SeatFacts = {
    shown: and(f.shown, e.shows),
    calls: f.calls + 1,
    acted: f.acted || acts(call),
    lastCall: call,
    lastBid: isBid(call) ? { bid: call, tag: e.tag } : f.lastBid,
    sinceOpening: s.opening !== null ? f.sinceOpening + 1 : f.sinceOpening,
    sincePartnerEntered: f.sincePartnerEntered === null ? null : f.sincePartnerEntered + 1,
    competed: theirFirst && acts(call) ? f.competed + 1 : f.competed,
    partnerActedSince: acts(call) ? false : f.partnerActedSince,
    partnerBidSince: acts(call) ? false : f.partnerBidSince,
    partnerBidSinceCall: false,
    ranFromDouble: isBid(call) ? runsFromDouble(s, seat) : f.ranFromDouble,
  }
  const pf = s.seats[partnerOf(seat)]
  const partner: SeatFacts = {
    ...pf,
    sincePartnerEntered: enters(call) && pf.sincePartnerEntered === null ? 0 : pf.sincePartnerEntered,
    partnerActedSince: pf.partnerActedSince || (acts(call) && pf.acted),
    partnerBidSince: pf.partnerBidSince || (isBid(call) && pf.acted),
    partnerBidSinceCall: pf.partnerBidSinceCall || (isBid(call) && pf.calls > 0),
  }
  const seats = s.seats.slice()
  seats[seat] = caller
  seats[partnerOf(seat)] = partner
  const own = s.sides[side]
  const ownNext: SideFacts = {
    fit: e.agree ?? own.fit,
    suits: e.showsSuit !== null && !own.suits.includes(e.showsSuit) ? own.suits.concat([e.showsSuit]) : own.suits,
    force: carry(own.force, call, e.force, e.asking !== null),
    asking: e.asking,
    lastBid: isBid(call) ? call : own.lastBid,
    firstActor: own.firstActor === null && acts(call) ? seat : own.firstActor,
  }
  const them = s.sides[1 - side]
  const themNext: SideFacts = isBid(call)
    ? { ...them, force: them.force === 'gameForcing' ? 'gameForcing' : 'none', asking: null }
    : them
  const sides = s.sides.slice()
  sides[side] = ownNext
  sides[1 - side] = themNext
  const flags = s.flags.slice()
  for (const x of e.sets) if (!flags.includes(x)) flags.push(x)
  return {
    seat: lho(seat),
    seats,
    sides,
    opening: s.opening === null && isBid(call) ? { seat, bid: call, tag: e.tag } : s.opening,
    standing: isBid(call) ? { bid: call, seat } : s.standing,
    doubled: isBid(call) ? 'undoubled' : call === DOUBLE ? 'doubled' : call === REDOUBLE ? 'redoubled' : s.doubled,
    trailingPasses: acts(call) ? 0 : s.trailingPasses + 1,
    depth: s.depth + 1,
    lastActions: acts(call) ? [{ seat, call }, ...s.lastActions].slice(0, 2) : s.lastActions,
    flags,
    leadingPasses: s.leadingPasses,
  }
}

/** The auction is over (`State.finished`). */
function finished(s: State): boolean {
  return (s.trailingPasses >= 3 && s.standing !== null) || (s.depth === 4 && s.trailingPasses === 4) ||
    s.leadingPasses >= 4
}

function legal(s: State, c: Code): boolean {
  if (finished(s)) return false
  if (c === PASS) return true
  if (isBid(c)) return s.standing === null || c > s.standing.bid
  if (s.standing === null) return false
  if (c === DOUBLE) return sideOf(s.standing.seat) !== sideOf(s.seat) && s.doubled === 'undoubled'
  return sideOf(s.standing.seat) === sideOf(s.seat) && s.doubled === 'doubled'
}

const dealables = new WeakMap<State, Mask>()

/** The hands the seat to call can be dealt (`State.dealable`): what it has
shown, within the HCP, aces and kings the other three seats leave. Kept for
each state. */
function dealable(s: State): Mask {
  let m = dealables.get(s)
  if (!m) dealables.set(s, (m = dealableOf(s)))
  return m
}

function dealableOf(s: State): Mask {
  const others = [lho(s.seat), partnerOf(s.seat), rho(s.seat)]
  const floor = (m: Metric): number => others.reduce((a, o) => a + (spread(s.seats[o].shown, m)?.[0] ?? 0), 0)
  const hcp = Math.max(0, DECK_HCP - floor(M_HCP))
  const aces = Math.max(0, PER_RANK - floor(M_ACES))
  const kings = Math.max(0, PER_RANK - floor(M_KINGS))
  const ceiling = termMask(plainTerm([
    { metric: M_HCP, range: { min: null, max: hcp } },
    { metric: M_ACES, range: { min: null, max: aces } },
    { metric: M_KINGS, range: { min: null, max: kings } },
  ]))
  return and(s.seats[s.seat].shown, ceiling)
}

/** The hands partner of the seat to call can hold (`State.partnerMask`). */
function partnerMask(s: State): Mask {
  const others = [s.seat, lho(s.seat), rho(s.seat)]
  const floor = others.reduce((a, o) => a + (spread(s.seats[o].shown, M_HCP)?.[0] ?? 0), 0)
  const ceiling = boundMask({ metric: M_HCP, range: { min: null, max: DECK_HCP - floor } })
  const shown = s.seats[partnerOf(s.seat)].shown
  const capped = and(shown, ceiling)
  return isEmpty(capped) ? shown : capped
}

function partnerBounds(s: State): Bounds {
  return boundsOf(partnerMask(s)) ?? DEFAULT_BOUNDS
}

// --- guards (`Bid/Core/Guard.lean`) -----------------------------------------------

type Value =
  | { t: 'nat'; v: number }
  | { t: 'bool'; v: boolean }
  | { t: 'seat'; v: Seat }
  | { t: 'bid'; v: Code; tag: string }
  | { t: 'strain'; v: number }
  | { t: 'call'; v: Code }
  | { t: 'force'; v: string }
  | { t: 'name'; v: string }
  | { t: 'strains'; v: number[] }
  | { t: 'names'; v: string[] }
  | { t: 'doubled'; v: string }

function valueEq(a: Value, b: Value): boolean {
  if (a.t !== b.t) return false
  if (a.t === 'strains' || a.t === 'names') {
    const x = a.v as (number | string)[]
    const y = b.v as (number | string)[]
    return x.length === y.length && x.every((e, i) => e === y[i])
  }
  if (a.t === 'bid') return a.v === b.v && a.tag === (b as { tag: string }).tag
  return a.v === b.v
}

function parseBid(j: any): Code {
  const level = j.level as number
  if (level < 1 || level > MAX_LEVEL) throw new Error(`not a bid: ${JSON.stringify(j)}`)
  return bidOf(level, parseStrain(j.strain))
}

function parseCall(j: any): Code {
  if (j === 'P') return PASS
  if (j === 'X') return DOUBLE
  if (j === 'XX') return REDOUBLE
  return parseBid(j)
}

function parseSeat(j: any): Seat {
  const s = SEAT_LETTERS.indexOf(j)
  if (s < 0) throw new Error(`not a seat: ${JSON.stringify(j)}`)
  return s
}

function parseValue(j: any): Value {
  switch (j[0]) {
    case 'nat': return { t: 'nat', v: j[1] }
    case 'bool': return { t: 'bool', v: j[1] }
    case 'seat': return { t: 'seat', v: parseSeat(j[1]) }
    case 'bid': return { t: 'bid', v: parseBid(j[1]), tag: j[2] }
    case 'strain': return { t: 'strain', v: parseStrain(j[1]) }
    case 'call': return { t: 'call', v: parseCall(j[1]) }
    case 'force': return { t: 'force', v: j[1] }
    case 'name': return { t: 'name', v: j[1] }
    case 'strains': return { t: 'strains', v: j[1].map(parseStrain) }
    case 'names': return { t: 'names', v: j[1] }
    case 'doubled': return { t: 'doubled', v: j[1] }
  }
  throw new Error(`not a value: ${JSON.stringify(j)}`)
}

type Who = 'me' | 'partner' | 'lho' | 'rho'
function whoAt(s: Seat, w: Who): Seat {
  return w === 'me' ? s : w === 'partner' ? partnerOf(s) : w === 'lho' ? lho(s) : rho(s)
}
/** `us` is the side of the seat to call. */
function teamAt(s: Seat, t: string): Side {
  return t === 'us' ? sideOf(s) : 1 - sideOf(s)
}

/** See `SeatField.range`: the width of the seat's shown HCP range, or with a
suit agreed, the narrower of that and its support-point range. */
function rangeOf(s: State, seat: Seat): number | null {
  const shown = s.seats[seat].shown
  const h = spread(shown, M_HCP)
  if (!h) return null
  const width = h[1] - h[0]
  const fit = s.sides[sideOf(seat)].fit
  if (fit === null) return width
  const sp = spread(shown, M_SP + fit)
  if (!sp) return null
  return Math.min(width, sp[1] - sp[0])
}

function readSeat(s: State, seat: Seat, f: string): Value | null {
  const x = s.seats[seat]
  switch (f) {
    case 'calls': return { t: 'nat', v: x.calls }
    case 'acted': return { t: 'bool', v: x.acted }
    case 'lastCall': return x.lastCall === null ? null : { t: 'call', v: x.lastCall }
    case 'lastBid': return x.lastBid === null ? null : { t: 'bid', v: x.lastBid.bid, tag: x.lastBid.tag }
    case 'sinceOpening': return { t: 'nat', v: x.sinceOpening }
    case 'sincePartnerEntered': return x.sincePartnerEntered === null ? null : { t: 'nat', v: x.sincePartnerEntered }
    case 'competed': return { t: 'nat', v: x.competed }
    case 'partnerActedSince': return { t: 'bool', v: x.partnerActedSince }
    case 'partnerBidSince': return { t: 'bool', v: x.partnerBidSince }
    case 'partnerBidSinceCall': return { t: 'bool', v: x.partnerBidSinceCall }
    case 'ranFromDouble': return { t: 'bool', v: x.ranFromDouble }
    case 'range': {
      const r = rangeOf(s, seat)
      return r === null ? null : { t: 'nat', v: r }
    }
  }
  throw new Error(`not a seat field: ${f}`)
}

function readSide(s: State, side: Side, f: string): Value | null {
  const x = s.sides[side]
  switch (f) {
    case 'fit': return x.fit === null ? null : { t: 'strain', v: x.fit }
    case 'suits': return { t: 'strains', v: x.suits }
    case 'force': return { t: 'force', v: x.force }
    case 'asking': return x.asking === null ? null : { t: 'name', v: x.asking }
    case 'lastBid': return x.lastBid === null ? null : { t: 'bid', v: x.lastBid, tag: '' }
    case 'firstActor': return x.firstActor === null ? null : { t: 'seat', v: x.firstActor }
    case 'acted': return { t: 'bool', v: x.firstActor !== null }
  }
  throw new Error(`not a side field: ${f}`)
}

/** An expression or guard, compiled to a function of the state. */
type ExprFn = (s: State) => Value | null
type GuardFn = (s: State) => boolean

function compileField(j: any): ExprFn {
  if (Array.isArray(j) && j[0] === 'seat') {
    const w = j[1] as Who
    const f = j[2] as string
    return (s) => readSeat(s, whoAt(s.seat, w), f)
  }
  if (Array.isArray(j) && j[0] === 'side') {
    const t = j[1] as string
    const f = j[2] as string
    return (s) => readSide(s, teamAt(s.seat, t), f)
  }
  switch (j) {
    case 'openingSeat': return (s) => (s.opening ? { t: 'seat', v: s.opening.seat } : null)
    case 'openingBid': return (s) => (s.opening ? { t: 'bid', v: s.opening.bid, tag: s.opening.tag } : null)
    case 'standingSeat': return (s) => (s.standing ? { t: 'seat', v: s.standing.seat } : null)
    case 'standingBid': return (s) => (s.standing ? { t: 'bid', v: s.standing.bid, tag: '' } : null)
    case 'standingLevel': return (s) => ({ t: 'nat', v: s.standing ? levelOf(s.standing.bid) : 0 })
    case 'doubled': return (s) => ({ t: 'doubled', v: s.doubled })
    case 'trailingPasses': return (s) => ({ t: 'nat', v: s.trailingPasses })
    case 'depth': return (s) => ({ t: 'nat', v: s.depth })
    case 'flags': return (s) => ({ t: 'names', v: s.flags })
  }
  throw new Error(`not a field: ${JSON.stringify(j)}`)
}

/** A part of a value (`Part.read`). */
function readPart(p: string, v: Value): Value | null {
  if (v.t === 'bid') {
    if (p === 'strain') return { t: 'strain', v: strainOf(v.v) }
    if (p === 'level') return { t: 'nat', v: levelOf(v.v) }
    if (p === 'gameLevel') return { t: 'nat', v: gameLevel(strainOf(v.v)) }
    if (p === 'tag') return { t: 'name', v: v.tag }
  }
  if (p === 'count' && (v.t === 'strains' || v.t === 'names')) return { t: 'nat', v: v.v.length }
  if (p === 'last' && v.t === 'strains') return v.v.length === 0 ? null : { t: 'strain', v: v.v[v.v.length - 1] }
  return null
}

function compileExpr(j: any): ExprFn {
  switch (j[0]) {
    case 'field': return compileField(j[1])
    case 'part': {
      const e = compileExpr(j[1])
      const p = j[2] as string
      return (s) => {
        const v = e(s)
        return v === null ? null : readPart(p, v)
      }
    }
    case 'lit': {
      const v = parseValue(j[1])
      return () => v
    }
    case 'who': {
      const w = j[1] as Who
      return (s) => ({ t: 'seat', v: whoAt(s.seat, w) })
    }
  }
  throw new Error(`not an expression: ${JSON.stringify(j)}`)
}

/** Does a kind of call hold for `c` (`CallClass.holds`)? */
function compileCallClass(j: any): (c: Code) => boolean {
  if (j === 'any') return () => true
  const levels = j[1] as number[]
  const strains = (j[2] as string[]).map(parseStrain)
  return (c) => isBid(c) && (levels.length === 0 || levels.includes(levelOf(c))) &&
    (strains.length === 0 || strains.includes(strainOf(c)))
}

function compileAmong(j: any): (s: State, v: Value) => boolean {
  switch (j[0]) {
    case 'cls': {
      const holds = compileCallClass(j[1])
      return (_, v) => (v.t === 'bid' || v.t === 'call') && holds(v.v)
    }
    case 'tag': {
      const t = j[1] as string
      return (_, v) => v.t === 'bid' && v.tag === t
    }
    case 'team': {
      const t = j[1] as string
      return (s, v) => v.t === 'seat' && sideOf(v.v) === teamAt(s.seat, t)
    }
    case 'strains': {
      const l = (j[1] as string[]).map(parseStrain)
      return (_, v) => v.t === 'strain' && l.includes(v.v)
    }
    case 'expr': {
      const e = compileExpr(j[1])
      return (s, v) => {
        const w = e(s)
        if (v.t === 'strain' && w?.t === 'strains') return w.v.includes(v.v)
        if (v.t === 'name' && w?.t === 'names') return w.v.includes(v.v)
        return false
      }
    }
  }
  throw new Error(`not an among: ${JSON.stringify(j)}`)
}

/** Where a value falls in order: counts by number, strains clubs to notrump. */
function orderOf(v: Value): number | null {
  return v.t === 'nat' || v.t === 'strain' ? v.v : null
}

function cmpHolds(op: string, a: Value, b: Value): boolean {
  if (op === '=') return valueEq(a, b)
  if (op === '!=') return !valueEq(a, b)
  const x = orderOf(a)
  const y = orderOf(b)
  if (x === null || y === null) return false
  switch (op) {
    case '<': return x < y
    case '<=': return x <= y
    case '>': return x > y
    case '>=': return x >= y
  }
  return false
}

function compileGuard(j: any): GuardFn {
  if (j === 'yes') return () => true
  switch (j[0]) {
    case 'and': {
      const g = compileGuard(j[1])
      const h = compileGuard(j[2])
      return (s) => g(s) && h(s)
    }
    case 'or': {
      const g = compileGuard(j[1])
      const h = compileGuard(j[2])
      return (s) => g(s) || h(s)
    }
    case 'not': {
      const g = compileGuard(j[1])
      return (s) => !g(s)
    }
    case 'holds': {
      const e = compileExpr(j[1])
      return (s) => {
        const v = e(s)
        return v !== null && !(v.t === 'bool' && v.v === false)
      }
    }
    case 'cmp': {
      const op = j[1] as string
      const a = compileExpr(j[2])
      const b = compileExpr(j[3])
      return (s) => {
        const x = a(s)
        const y = b(s)
        return x !== null && y !== null && cmpHolds(op, x, y)
      }
    }
    case 'mem': {
      const e = compileExpr(j[1])
      const among = compileAmong(j[2])
      return (s) => {
        const v = e(s)
        return v !== null && among(s, v)
      }
    }
  }
  throw new Error(`not a guard: ${JSON.stringify(j)}`)
}

// --- rules and systems (`Bid/Core/Rule.lean`) -------------------------------------

/** The call a rule makes: a fixed call, or the `n`th cheapest bid in a strain
above the standing bid. */
type CallPattern = { kind: 'fixed'; call: Code } | { kind: 'cheapest'; strain: number; n: number }

function callAt(s: State, p: CallPattern): Code | null {
  if (p.kind === 'fixed') return p.call
  let seen = 0
  for (let b = 0; b < BIDS; b++) {
    if (strainOf(b) !== p.strain) continue
    if (s.standing !== null && !(b > s.standing.bid)) continue
    if (seen === p.n) return b
    seen++
  }
  return null
}

/** What a rule says, in words (`Meaning`). */
interface Meaning {
  shows: string[]
  denies: string[]
  why: string
  instruction: string
  alias: string
  convention: string
}

interface Rule {
  guard: GuardFn
  call: CallPattern
  needs: ByFit<Needs | null>
  catchAll: boolean
  priority: number
  force: Force
  asking: string | null
  agree: number | null
  sets: string[]
  tag: string
  meaning: Meaning
}

interface Situation {
  guard: GuardFn
  fallback: boolean
  isPartial: boolean
  domain: Constraint
  rules: Rule[]
}

interface Rules {
  root: Situation
  situations: Situation[]
  maxDepth: number
}

/** A call the system offers, the rule that makes it, its tier, the hands the
rule needs there, and its place among the offers (`Offer`). */
interface Offer {
  rule: Rule
  call: Code
  tier: number
  needs: Constraint
}

/** The offers at a position: `offers` in the order made, and again in the
order `best` takes them (earlier tier, then higher priority, then first made);
the catch-all; the domain (`Offers`). */
interface Offers {
  offers: Offer[]
  ranked: Offer[]
  catchAll: Offer | null
  domain: Constraint
  /** How many tiers the offers come from. */
  tiers: number
}

function parseRule(j: any): Rule {
  const p = j.call
  return {
    guard: compileGuard(j.guard),
    call: p[0] === 'fixed' ? { kind: 'fixed', call: parseCall(p[1]) } : { kind: 'cheapest', strain: parseStrain(p[1]), n: p[2] },
    needs: parseByFit(j.needs, (x) => (x === null ? null : parseNeeds(x))),
    catchAll: j.catchAll,
    priority: j.priority,
    force: j.force,
    asking: j.asking,
    agree: j.agree === null ? null : parseSuit(j.agree),
    sets: j.sets,
    tag: j.tag,
    meaning: j.meaning,
  }
}

function parseSituation(j: any, rule: (r: any) => Rule): Situation {
  return {
    guard: compileGuard(j.guard),
    fallback: j.fallback,
    isPartial: j.isPartial,
    domain: parseConstraint(j.domain),
    rules: j.rules.map(rule),
  }
}

/** The system a decision table holds: pooled (`rules` holds each rule once and
situations their places) or each situation with its rules written out. */
export function parseRules(j: any): Rules {
  if ('rules' in j) {
    const pool: Rule[] = j.rules.map(parseRule)
    const look = (i: any): Rule => {
      const r = pool[i]
      if (!r) throw new Error(`no rule at ${i}`)
      return r
    }
    return { root: parseSituation(j.root, look), situations: j.situations.map((x: any) => parseSituation(x, look)), maxDepth: j.maxDepth }
  }
  return {
    root: parseSituation(j.root, parseRule),
    situations: j.situations.map((x: any) => parseSituation(x, parseRule)),
    maxDepth: j.maxDepth,
  }
}

/** The situations whose rules apply at `s`, in tiers (`System.tiers`). */
function tiers(sys: Rules, s: State): Situation[] {
  if (finished(s) || s.depth >= sys.maxDepth) return []
  if (s.depth === 0) return [sys.root]
  const most = (fallback: boolean): Situation | undefined =>
    sys.situations.find((x) => x.fallback === fallback && x.guard(s))
  const x = most(false)
  if (x) {
    if (!x.isPartial) return [x]
    const f = most(true)
    return f ? [x, f] : [x]
  }
  const f = most(true)
  return f ? [f] : []
}

/** Does `a` beat `b` for a hand both fit (`Offer.beats`)? */
function beats(a: Offer, b: Offer): boolean {
  return a.tier < b.tier || (a.tier === b.tier && a.rule.priority > b.rule.priority)
}

/** The offers of the tiers at `s`, given the hands the seat can hold
(`offersWith`, `offersOf`, `offerTier`). */
function offersAt(sys: Rules, s: State, holdable: Mask): Offers {
  const ts = tiers(sys, s)
  const fit = fitIndex(s.sides[sideOf(s.seat)].fit)
  let bounds: Bounds | null = null
  const partner = (): Bounds => (bounds ??= partnerBounds(s))
  const offers: Offer[] = []
  let catchAll: Offer | null = null
  const taken = new Set<Code>()
  ts.forEach((x, tier) => {
    const tierOffers: Offer[] = []
    let tierCatch: Offer | null = null
    for (const r of x.rules) {
      const c = callAt(s, r.call)
      if (c === null) continue
      if (!(r.guard(s) && legal(s, c)) || taken.has(c)) continue
      if (tierOffers.some((o) => o.call === c)) continue
      const n = r.needs[fit]
      if (n === null) continue
      const needs = resolveNeeds(n, partner)
      if (r.catchAll) {
        if (tierCatch === null) tierCatch = { rule: r, call: c, tier, needs }
        continue
      }
      const m = fastMask(needs)
      if (isEmpty(m) || !intersects(m, holdable)) continue
      tierOffers.push({ rule: r, call: c, tier, needs })
    }
    catchAll = catchAll ?? tierCatch
    offers.push(...tierOffers)
    for (const o of tierOffers) taken.add(o.call)
    if (catchAll) taken.add((catchAll as Offer).call)
  })
  return { offers, ranked: rank(offers), catchAll, domain: ts.length > 0 ? ts[0].domain : ANY, tiers: ts.length }
}

/** The offers in the order `best` takes them: the first that fits is the one
that fits and no other fitting offer beats, the first made among equals. */
function rank(offers: Offer[]): Offer[] {
  return offers.map((o, i) => ({ o, i }))
    .sort((a, b) => (beats(a.o, b.o) ? -1 : beats(b.o, a.o) ? 1 : a.i - b.i))
    .map((x) => x.o)
}

/** The offer of `call`, if there is one (`Offers.find`). */
function findOffer(o: Offers, call: Code): Offer | null {
  return o.offers.find((x) => x.call === call) ?? (o.catchAll?.call === call ? o.catchAll : null)
}

/** The offer class `i` with its honours at `p` takes (`pickClass`): the best
that fits, else the catch-all if the hand is within its needs and the domain
and the deck allows it. `candidates` are the ranked offers to try. */
function pickClass(o: Offers, candidates: Offer[], dealable: boolean, i: number, p: Placement): Offer | null {
  for (const x of candidates) if (holdsAt(x.needs, i, p)) return x
  const c = o.catchAll
  if (c && holdsAt(c.needs, i, p) && holdsAt(o.domain, i, p) && dealable) return c
  return null
}

/** The classes whose best offer is one of `call`, given each offer's mask
and the classes no offer takes, given the masks `maskOf` reads. */
function wonBy(ranked: Offer[], call: Code, maskOf: (k: Constraint) => Mask): { picked: Mask; taken: Mask } {
  let taken = emptyMask()
  let picked = emptyMask()
  for (const x of ranked) {
    const m = maskOf(x.needs)
    if (x.call === call) picked = or(picked, andNot(m, taken))
    taken = or(taken, m)
  }
  return { picked, taken }
}

/** The classes that show `call` at a position with offers `o` (`shownIn`,
which `shownBy` is proved equal to). Where no offer asks where honours are,
each class picks at the default placement, read off masks. Where one does, a
class the seat can hold shows `call` if some placement picks it; only classes
some term on where honours are can hold need their placements tried. */
function shownIn(o: Offers, dealable: Mask, holdable: Mask, call: Code): Mask {
  const refined = o.offers.some((x) => hasPlaced(x.needs))
  if (!refined) {
    const { picked, taken } = wonBy(o.ranked, call, fastMask)
    if (o.catchAll === null || o.catchAll.call !== call) return picked
    const rest = and(and(defaultMask(o.catchAll.needs), defaultMask(o.domain)), dealable)
    return or(picked, andNot(rest, taken))
  }
  let sensitive = placedMask(o.domain)
  for (const x of o.offers) sensitive = or(sensitive, placedMask(x.needs))
  if (o.catchAll) sensitive = or(sensitive, placedMask(o.catchAll.needs))
  const { picked, taken } = wonBy(o.ranked, call, fastMask)
  let shown = picked
  if (o.catchAll !== null && o.catchAll.call === call) {
    const rest = and(and(fastMask(o.catchAll.needs), fastMask(o.domain)), dealable)
    shown = or(shown, andNot(rest, taken))
  }
  shown = andNot(and(shown, holdable), sensitive)
  const masks = o.ranked.map((x) => fastMask(x.needs))
  forEachMember(and(sensitive, holdable), (i) => {
    const candidates = o.ranked.filter((_, k) => testBit(masks[k], i))
    const d = testBit(dealable, i)
    for (const p of placementsOf(i)) {
      if (pickClass(o, candidates, d, i, p)?.call === call) {
        setBit(shown, i)
        return
      }
    }
  })
  return shown
}

/** The suit a bid shows naturally: its own, when some term of what it needs
asks four or more cards there (`showsSuitOf`). */
function showsSuitOf(call: Code, needs: Constraint): number | null {
  if (!isBid(call) || strainOf(call) === NOTRUMP) return null
  const t = strainOf(call)
  const shows = needs.terms.some((term) => term.bounds.some((b) =>
    b.metric === M_LENGTH + t && b.range.min !== null && b.range.min >= 4))
  return shows ? t : null
}

/** The state after `call` (`System.advance`). */
function advance(sys: Rules, s: State, call: Code): State {
  if (call === PASS && s.standing === null) {
    return { ...start(lho(s.seat)), leadingPasses: s.leadingPasses + 1 }
  }
  const holdable = dealable(s)
  const offers = offersAt(sys, s, holdable)
  const o = findOffer(offers, call)
  if (o === null) return step(s, call, plainEffects(FULL))
  const r = o.rule
  return step(s, call, {
    shows: shownIn(offers, holdable, holdable, call),
    force: r.force,
    asking: r.asking,
    agree: r.agree,
    showsSuit: showsSuitOf(call, o.needs),
    sets: r.sets,
    tag: r.tag,
  })
}

// --- what a call says (`Bid/Build/When.lean`, `Bid/Build/Write.lean`) -------------

/** What an atom bounds: a metric, where honours are, a suit comparison, or a
note (`Quantity`). */
type Quantity =
  | { kind: 'metric'; metric: Metric }
  | { kind: 'placed'; placed: Placed }
  | { kind: 'longer'; longer: Longer }
  | { kind: 'note'; text: string }

/** A quantity and its range; a comparison or a note has none (`Atom`). */
type Atom = { q: Quantity; range: Range | null }

const METRIC_NAMES: [string, number | null][] = [
  ['hcp', null], ['tp', null], ['sp', 0], ['sp', 1], ['sp', 2], ['sp', 3], ['r20', null],
  ['len', 0], ['len', 1], ['len', 2], ['len', 3], ['short', null], ['dbl', null], ['aces', null],
  ['kings', null], ['qj', null],
]
const PLACED_NAMES: Record<PlacedKind, string> = { top: 'top', ak: 'ak', sideAk: 'sideak' }

/** The fixed order factoring reads quantities in: by name, then suit (`Quantity.name`). */
function quantityName(q: Quantity): string[] {
  switch (q.kind) {
    case 'metric': {
      const [name, suit] = METRIC_NAMES[q.metric]
      return [name, suit === null ? '' : SUIT_LETTERS[suit]]
    }
    case 'placed':
      return [PLACED_NAMES[q.placed.kind], SUIT_LETTERS[q.placed.suit]]
    case 'longer':
      return ['longer', SUIT_LETTERS[q.longer.longer], SUIT_LETTERS[q.longer.shorter], q.longer.orEqual ? '=' : '']
    case 'note':
      return ['note', q.text]
  }
}

/** A quantity as one string, equal exactly when the quantities are. */
function quantityKey(q: Quantity): string {
  return `${q.kind}\u0000${quantityName(q).join('\u0000')}`
}

function rangeEqual(a: Range | null, b: Range | null): boolean {
  return a === null || b === null ? a === b : a.min === b.min && a.max === b.max
}

function atomEqual(a: Atom, b: Atom): boolean {
  return quantityKey(a.q) === quantityKey(b.q) && rangeEqual(a.range, b.range)
}

function atomsEqual(a: Atom[], b: Atom[]): boolean {
  return a.length === b.length && a.every((x, i) => atomEqual(x, b[i]))
}

function hasAtom(t: Atom[], a: Atom): boolean {
  return t.some((x) => atomEqual(x, a))
}

function lexLt(a: string[], b: string[]): boolean {
  for (let i = 0; i < Math.min(a.length, b.length); i++) if (a[i] !== b[i]) return a[i] < b[i]
  return a.length < b.length
}

/** The first of each run of equal items, in order (`dedupe`). */
function dedupe<T>(xs: T[], eq: (a: T, b: T) => boolean): T[] {
  const out: T[] = []
  for (const x of xs) if (!out.some((y) => eq(y, x))) out.push(x)
  return out
}

/** Atoms in one fixed order, by quantity, so equal sets are equal lists (`canon`). */
function canon(xs: Atom[]): Atom[] {
  const name = xs.map((a) => quantityName(a.q))
  return xs.map((a, i) => ({ a, i }))
    .sort((x, y) => (lexLt(name[x.i], name[y.i]) ? -1 : lexLt(name[y.i], name[x.i]) ? 1 : x.i - y.i))
    .map((x) => x.a)
}

/** The values two ranges share, if any (`Range.meet`). */
function meet(a: Range, b: Range): Range | null {
  const lo = a.min !== null && b.min !== null ? Math.max(a.min, b.min) : (a.min ?? b.min)
  const hi = a.max !== null && b.max !== null ? Math.min(a.max, b.max) : (a.max ?? b.max)
  return lo !== null && hi !== null && lo > hi ? null : { min: lo, max: hi }
}

function longerEqual(a: Longer, b: Longer): boolean {
  return a.longer === b.longer && a.shorter === b.shorter && a.orEqual === b.orEqual
}

/** A term's atoms in normal form: each quantity's ranges intersected, each
comparison and note once; null if two ranges on one quantity do not meet
(`normalTerm`). */
function normalTerm(t: Term): Atom[] | null {
  const ranged: { q: Quantity; range: Range }[] = [
    ...t.bounds.map((b) => ({ q: { kind: 'metric', metric: b.metric } as Quantity, range: b.range })),
    ...t.placed.map((x) => ({ q: { kind: 'placed', placed: x.placed } as Quantity, range: x.range })),
  ]
  const merged: { q: Quantity; range: Range }[] = []
  for (const x of ranged) {
    const k = quantityKey(x.q)
    const held = merged.find((m) => quantityKey(m.q) === k)
    if (!held) {
      merged.push(x)
      continue
    }
    const m = meet(held.range, x.range)
    if (m === null) return null
    held.range = m
  }
  return canon([
    ...merged,
    ...dedupe(t.longer, longerEqual).map((l) => ({ q: { kind: 'longer', longer: l } as Quantity, range: null })),
    ...dedupe(t.notes, (a, b) => a === b).map((n) => ({ q: { kind: 'note', text: n } as Quantity, range: null })),
  ])
}

/** A `when`, built as the runtimes read it (`When`): a range per key, per
suit for those by suit, the trump with those counted for one. */
interface WhenBuild {
  hcp: Range | null
  totalPoints: Range | null
  supportPoints: [number, Range] | null
  ruleOf20: Range | null
  length: (Range | null)[]
  shortness: Range | null
  doubletons: Range | null
  aces: Range | null
  kings: Range | null
  qj: Range | null
  top: (Range | null)[]
  ak: (Range | null)[]
  sideAk: [number, Range] | null
  longer: Longer[]
  notes: string[]
  anyOf: WhenBuild[] | null
  allOf: WhenBuild[]
}

function emptyWhen(): WhenBuild {
  return {
    hcp: null, totalPoints: null, supportPoints: null, ruleOf20: null, length: [null, null, null, null],
    shortness: null, doubletons: null, aces: null, kings: null, qj: null, top: [null, null, null, null],
    ak: [null, null, null, null], sideAk: null, longer: [], notes: [], anyOf: null, allOf: [],
  }
}

/** `w` with a range set by `set` if `free` says its key is free, else with
one more group of `allOf` that has only that range (`When.put`). */
function put(w: WhenBuild, free: boolean, set: (w: WhenBuild) => void): void {
  if (free) {
    set(w)
    return
  }
  const g = emptyWhen()
  set(g)
  w.allOf.push(g)
}

/** `w` with one more atom (`When.add`). */
function addAtom(w: WhenBuild, a: Atom): void {
  const q = a.q
  if (q.kind === 'longer') {
    w.longer.push(q.longer)
    return
  }
  if (q.kind === 'note') {
    w.notes.push(q.text)
    return
  }
  const r = a.range
  if (r === null) return
  if (q.kind === 'placed') {
    const t = q.placed.suit
    if (q.placed.kind === 'sideAk') put(w, w.sideAk === null, (v) => { v.sideAk = [t, r] })
    else {
      const k = q.placed.kind
      put(w, w[k][t] === null, (v) => { v[k][t] = r })
    }
    return
  }
  const m = q.metric
  if (m >= M_SP && m < M_SP + SUIT_COUNT) put(w, w.supportPoints === null, (v) => { v.supportPoints = [m - M_SP, r] })
  else if (m >= M_LENGTH && m < M_LENGTH + SUIT_COUNT) put(w, w.length[m - M_LENGTH] === null, (v) => { v.length[m - M_LENGTH] = r })
  else {
    const key = ({ [M_HCP]: 'hcp', [M_TOTAL]: 'totalPoints', [M_R20]: 'ruleOf20', [M_SHORTNESS]: 'shortness',
      [M_DOUBLETONS]: 'doubletons', [M_ACES]: 'aces', [M_KINGS]: 'kings', [M_QJ]: 'qj' } as Record<number, string>)[m] as
      'hcp' | 'totalPoints' | 'ruleOf20' | 'shortness' | 'doubletons' | 'aces' | 'kings' | 'qj'
    put(w, w[key] === null, (v) => { v[key] = r })
  }
}

/** A comparison as text, `H>S` or `H>=S` (`longerText`). */
function longerText(l: Longer): string {
  return SUIT_LETTERS[l.longer] + (l.orEqual ? '>=' : '>') + SUIT_LETTERS[l.shorter]
}

/** A term's `when`: its atoms, the comparisons in the order of their text (`termWhen`). */
function termWhen(atoms: Atom[]): WhenBuild {
  const w = emptyWhen()
  for (const a of atoms) addAtom(w, a)
  const text = w.longer.map(longerText)
  w.longer = w.longer.map((l, i) => ({ l, i }))
    .sort((a, b) => (text[a.i] < text[b.i] ? -1 : text[a.i] > text[b.i] ? 1 : a.i - b.i))
    .map((x) => x.l)
  return w
}

function project(t: Atom[], keys: string[]): Atom[] {
  return t.filter((a) => keys.includes(quantityKey(a.q)))
}

/** Are the terms every combination of their projections on the groups (`isProduct`)? */
function isProduct(terms: Atom[][], groups: string[][]): boolean {
  let count = 1
  for (const g of groups) count *= dedupe(terms.map((t) => project(t, g)), atomsEqual).length
  return count === terms.length
}

/** The quantities, as keys, in groups that vary independently (`groups`). */
function groupsOf(terms: Atom[][]): string[][] {
  const qs = dedupe(terms.flatMap((t) => t.map((a) => a.q)), (a, b) => quantityKey(a) === quantityKey(b))
    .sort((a, b) => (lexLt(quantityName(a), quantityName(b)) ? -1 : lexLt(quantityName(b), quantityName(a)) ? 1 : 0))
  const keys = qs.map(quantityKey)
  const parent = new Map(keys.map((k) => [k, k]))
  const find = (k: string): string => {
    for (let i = 0; i < keys.length; i++) {
      const p = parent.get(k)
      if (p === undefined || p === k) break
      k = p
    }
    return k
  }
  for (let i = 0; i < keys.length; i++) {
    for (let j = i + 1; j < keys.length; j++) {
      const a = keys[i]
      const b = keys[j]
      if (find(a) === find(b)) continue
      const pab = dedupe(terms.map((t) => project(t, [a, b])), atomsEqual)
      if (!isProduct(pab, [[a], [b]])) {
        const rb = find(b)
        const ra = find(a)
        parent.set(rb, ra)
      }
    }
  }
  const byRoot = new Map<string, string[]>()
  for (const k of keys) {
    const r = find(k)
    const g = byRoot.get(r)
    if (g) g.push(k)
    else byRoot.set(r, [k])
  }
  const gs = [...byRoot.values()]
  return isProduct(terms, gs) ? gs : [keys]
}

function atLeast(held: number | null, bound: number | null): boolean {
  return bound === null || (held !== null && held >= bound)
}

function atMost(held: number | null, bound: number | null): boolean {
  return bound === null || (held !== null && held <= bound)
}

/** Does a bound `held` meet `bound` at least as tightly (`fits`)? */
function boundFits(bound: Range | null, held: Range | null): boolean {
  if (bound === null) return true
  return held !== null && atLeast(held.min, bound.min) && atMost(held.max, bound.max)
}

/** Does every hand `narrow` admits meet `broad` (`within`)? */
function within(narrow: Atom[], broad: Atom[]): boolean {
  return broad.every((x) => {
    const k = quantityKey(x.q)
    const held = narrow.find((a) => quantityKey(a.q) === k)
    return held !== undefined && boundFits(x.range, held.range)
  })
}

/** The terms less any a broader one admits (`dropCovered`). */
function dropCovered(terms: Atom[][]): Atom[][] {
  const beats = (u: number, t: number): boolean =>
    u !== t && within(terms[t], terms[u]) && (!within(terms[u], terms[t]) || u < t)
  return terms.filter((_, t) => !terms.some((_, u) => beats(u, t)))
}

/** Every way to take one of each list (`combos`). */
function combos<T>(ls: T[][]): T[][] {
  if (ls.length === 0) return [[]]
  const rest = combos(ls.slice(1))
  return ls[0].flatMap((x) => rest.map((r) => [x, ...r]))
}

/** Does every way to take one case of each choice cover a term (`factors`)? */
function factors(rest: Atom[][], choices: Atom[][][]): boolean {
  return combos(choices).every((cs) => rest.some((t) => t.every((a) => cs.some((c) => hasAtom(c, a)))))
}

/** The HCP no hand has: an unsatisfiable `when` asks for at least this. */
const UNSATISFIABLE_HCP = 99

/** The `when` of a constraint (`whenOf`). */
function whenOf(k: Constraint): WhenBuild {
  const normal = dedupe(k.terms.map(normalTerm).filter((t): t is Atom[] => t !== null), atomsEqual)
  const terms = dropCovered(normal)
  if (terms.length === 0) {
    const w = emptyWhen()
    w.hcp = { min: UNSATISFIABLE_HCP, max: null }
    w.notes = ['unsatisfiable']
    return w
  }
  const shared = terms[0].filter((a) => terms.every((t) => hasAtom(t, a)))
  const rest = dedupe(terms.map((t) => t.filter((a) => !hasAtom(shared, a))), atomsEqual)
  const w = termWhen(shared)
  if (rest.length <= 1) return w
  const choices = groupsOf(rest).map((g) => dedupe(rest.map((t) => project(t, g)), atomsEqual))
  if (!factors(rest, choices)) w.anyOf = rest.map(termWhen)
  else if (choices.length === 1) w.anyOf = choices[0].map(termWhen)
  else for (const cs of choices) w.allOf.push({ ...emptyWhen(), anyOf: cs.map(termWhen) })
  return w
}

/** A `when` built here, as `bidc` writes it: each key it has, in a
fixed order (`When.toJson`). */
type WhenJson = Record<string, unknown>

function limits(r: Range): Record<string, number> {
  const o: Record<string, number> = {}
  if (r.min !== null) o.min = r.min
  if (r.max !== null) o.max = r.max
  return o
}

function whenJson(w: WhenBuild): WhenJson {
  const o: WhenJson = {}
  const range = (k: string, r: Range | null) => { if (r !== null) o[k] = limits(r) }
  const suits = (k: string, rs: (Range | null)[]) => {
    const e: Record<string, unknown> = {}
    rs.forEach((r, s) => { if (r !== null) e[SUIT_LETTERS[s]] = limits(r) })
    if (Object.keys(e).length > 0) o[k] = e
  }
  const trump = (k: string, r: [number, Range] | null) => {
    if (r !== null) o[k] = { trump: SUIT_LETTERS[r[0]], ...limits(r[1]) }
  }
  range('hcp', w.hcp)
  range('totalPoints', w.totalPoints)
  trump('supportPoints', w.supportPoints)
  range('ruleOf20', w.ruleOf20)
  suits('length', w.length)
  range('shortness', w.shortness)
  range('doubletons', w.doubletons)
  range('aces', w.aces)
  range('kings', w.kings)
  range('qj', w.qj)
  suits('top', w.top)
  suits('ak', w.ak)
  trump('sideAk', w.sideAk)
  if (w.longer.length > 0) {
    o.longer = w.longer.map((l) => ({
      longer: SUIT_LETTERS[l.longer], shorter: SUIT_LETTERS[l.shorter], ...(l.orEqual ? { orEqual: true } : {}),
    }))
  }
  if (w.notes.length > 0) o.notes = w.notes
  if (w.anyOf !== null) o.anyOf = w.anyOf.map(whenJson)
  if (w.allOf.length > 0) o.allOf = w.allOf.map(whenJson)
  return o
}

/** The call a code stands for (`callJson`). */
export function callOf(c: Code): Call {
  if (isBid(c)) return { kind: 'bid', level: levelOf(c) as Level, strain: STRAIN_LETTERS[strainOf(c)] as Strain }
  return c === PASS ? { kind: 'pass' } : c === DOUBLE ? { kind: 'double' } : { kind: 'redouble' }
}

/** The code of a call. */
export function codeOf(c: Call): Code {
  if (c.kind === 'pass') return PASS
  if (c.kind === 'double') return DOUBLE
  if (c.kind === 'redouble') return REDOUBLE
  return bidOf(c.level, STRAIN_LETTERS.indexOf(c.strain))
}

const SUIT_SYMBOLS = ['♣', '♦', '♥', '♠']

/** A call as people read it: `2♣`, `1NT`, `Pass`, `X`, `XX` (`callDisplay`). */
function callDisplay(c: Code): string {
  if (isBid(c)) return `${levelOf(c)}${strainOf(c) === NOTRUMP ? 'NT' : SUIT_SYMBOLS[strainOf(c)]}`
  return c === PASS ? 'Pass' : c === DOUBLE ? 'X' : 'XX'
}

/** How far a tier's priorities sit below the tier before it (`tierStep`). */
const TIER_STEP = 1000

/** A call the system makes at a position, and what it means there
(`Node`): the hands it needs, its text, and its priority. */
export interface CallOption {
  call: Call
  when: When
  display: string
  promises: string[]
  denies: string[]
  why: string
  convention: string
  instruction: string
  priority: number
}

/** The option offer `x` is among offers `o`, the catch-all or not (`expansionOf`, `Node`). */
function optionOf(o: Offers, x: Offer, isCatchAll: boolean): CallOption {
  const m = x.rule.meaning
  return {
    call: callOf(x.call),
    when: isCatchAll ? {} : (whenJson(whenOf(x.needs)) as When),
    display: m.alias === '' ? callDisplay(x.call) : m.alias,
    promises: m.shows,
    denies: m.denies,
    why: m.why,
    convention: m.convention,
    instruction: m.instruction,
    priority: isCatchAll ? x.rule.priority - TIER_STEP * (o.tiers - 1) * 2 : x.rule.priority - TIER_STEP * x.tier,
  }
}

/** An option as the export writes a node (`Node.meaningFields`): the text
fields left out when empty. */
export function optionJson(o: CallOption): Record<string, unknown> {
  const out: Record<string, unknown> = { call: o.call, when: o.when, display: o.display, promises: o.promises }
  if (o.denies.length > 0) out.denies = o.denies
  if (o.why !== '') out.why = o.why
  if (o.convention !== '') out.conventionId = o.convention
  if (o.instruction !== '') out.instruction = o.instruction
  if (o.priority !== 0) out.priority = o.priority
  return out
}

// --- hands ------------------------------------------------------------------------

/** A hand as its class's index and its placement (`classOfCards`). */
interface HandFacts {
  index: number
  placement: Placement
}

/** The class and placement of thirteen distinct cards, two letters each,
suit first; throws on anything else. */
export function handOf(cards: readonly string[]): HandFacts {
  if (cards.length !== HAND_SIZE || new Set(cards).size !== HAND_SIZE) {
    throw new Error(`a hand is ${HAND_SIZE} distinct cards: ${cards.join(' ')}`)
  }
  const length = [0, 0, 0, 0]
  const placement = [0, 0, 0, 0]
  let hcp = 0
  let aces = 0
  let kings = 0
  for (const card of cards) {
    const t = card.length === 2 ? SUIT_LETTERS.indexOf(card[0]) : -1
    const r = card.length === 2 ? RANK_LETTERS.indexOf(card[1]) : -1
    if (t < 0 || r < 0) throw new Error(`not a card: ${card}`)
    length[t]++
    const rank = RANK_LETTERS[r]
    if (rank === 'A') {
      hcp += ACE_HCP
      aces++
      placement[t] |= HELD_ACE
    } else if (rank === 'K') {
      hcp += KING_HCP
      kings++
      placement[t] |= HELD_KING
    } else if (rank === 'Q') {
      hcp += QUEEN_HCP
      placement[t] |= HELD_QUEEN
    } else if (rank === 'J') hcp += JACK_HCP
  }
  const index = U.index.get(classKey(length[0], length[1], length[2], hcp, aces, kings))
  if (index === undefined) throw new Error(`no class for ${cards.join(' ')}`)
  return { index, placement }
}

// --- the bidder -------------------------------------------------------------------

/** The most auctions whose states a bidder keeps. */
const STATE_CACHE_SIZE = 4096

/** A system as an index of compiled systems names it: its id, title and
summary, and the system itself, its module loaded only when asked for. */
export interface SystemEntry {
  id: string
  title: string
  summary: string
  load: () => Promise<System>
}

/** A bidding system: the calls it makes, and what each means. Each system
`bidc` compiles is a subclass of this, `Sayc` for `sayc`, holding its decision
table and naming itself. */
export class System {
  /** The system's id, title and summary, as its `.bid` files give them. */
  static readonly id: string = ''
  static readonly title: string = ''
  static readonly summary: string = ''
  /** The system's decision table, as JSON text. */
  static readonly TABLE: string = ''

  readonly rules: Rules
  private readonly states = new Map<string, State>()

  /** The system in a parsed decision table; by default, the class's own,
  `TABLE`. */
  constructor(table?: unknown) {
    this.rules = parseRules(table ?? JSON.parse((this.constructor as typeof System).TABLE))
  }

  /** The state after `calls`, North dealing, passes before the first bid left
  out (`System.replay`); each prefix's state is kept for the next auction. */
  replay(calls: Code[]): State {
    let i = 0
    while (i < calls.length && calls[i] === PASS) i++
    const rest = calls.slice(i)
    let s = start(NORTH)
    let key = ''
    for (const c of rest) {
      key += `${c},`
      const known = this.states.get(key)
      if (known) {
        s = known
        continue
      }
      s = advance(this.rules, s, c)
      if (this.states.size >= STATE_CACHE_SIZE) this.states.clear()
      this.states.set(key, s)
    }
    return s
  }

  /** The call the system makes after `auction` holding `cards` (thirteen,
  two letters each, suit first: `SA`), or null where it has none
  (`System.bidAfter`). Throws on a hand that is not thirteen distinct
  cards. */
  bid(auction: readonly Call[], cards: readonly string[]): Call | null {
    const hand = handOf(cards)
    const s = this.replay(auction.map(codeOf))
    const o = offersAt(this.rules, s, dealable(s))
    for (const x of o.ranked) if (holdsAt(x.needs, hand.index, hand.placement)) return callOf(x.call)
    return o.catchAll === null ? null : callOf(o.catchAll.call)
  }

  /** The offers after `auction` some hand the seat can hold takes, in the
  order the export writes them, each with whether it is the catch-all. None
  after passes alone: the position after them is the opening position, from a
  later seat. */
  private *made(auction: readonly Call[]): Generator<[Offers, Offer, boolean]> {
    if (auction.length > 0 && auction.every((c) => c.kind === 'pass')) return
    const s = this.replay(auction.map(codeOf))
    const holdable = dealable(s)
    const o = offersAt(this.rules, s, holdable)
    const items: [Offer, boolean][] = o.offers.map((x) => [x, false])
    if (o.catchAll !== null) items.push([o.catchAll, true])
    for (const [x, isCatchAll] of items) {
      if (intersects(shownIn(o, holdable, holdable, x.call), holdable)) yield [o, x, isCatchAll]
    }
  }

  /** Each call the system makes after `auction` for some hand the seat can
  hold, with what it means there: the children of the export's node for the
  auction, in its order. */
  calls(auction: readonly Call[]): CallOption[] {
    return [...this.made(auction)].map(([o, x, isCatchAll]) => optionOf(o, x, isCatchAll))
  }

  /** Does the system make any call after `auction`: is `calls` not empty? */
  hasCalls(auction: readonly Call[]): boolean {
    return !this.made(auction).next().done
  }
}
