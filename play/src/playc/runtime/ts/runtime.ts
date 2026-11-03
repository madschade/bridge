// The TypeScript runtime for compiled card-play strategies.
//
// Strategies are not interpreted here: `playc build` compiles each `.play`
// strategy to its own module (`<id>.ts`), whose `choose` walks the strategy's
// situations and rules as straight-line code. This file holds only what those
// modules are written in — the language's primitives — and is a port of the
// Python runtime, kept to the same behaviour by `playc conform`:
//
//   core/cards.py   cards, seats, the deck
//   core/rng.py     SplitMix64, drawn in the same order as Python
//   core/engine.py  the laws of play: Contract, Trick, View, Table
//   core/facts.py   the facts a strategy is written in
//   runtime/bot.py  choosing among candidates, judging, looking ahead
//
// Cards are two-character strings, suit then rank (`SA`, `HT`, `C2`); seats
// are `N E S W`. A set of cards is a `Set<string>`. Wherever order matters —
// candidates, picks, dealing imagined hands — it is the canonical order:
// clubs to spades, two to ace, exactly as in Python.

// --- cards ---------------------------------------------------------------------

export type Card = string
export type Seat = string
export type CardSet = Set<Card>

export const SUITS = 'CDHS'
export const RANKS = '23456789TJQKA'
export const SEATS = 'NESW'
export const DENOMS = 'CDHSN'
export const HONOURS = 'TJQKA'

export const DECK: readonly Card[] = [...SUITS].flatMap((s) => [...RANKS].map((r) => s + r))

export const EMPTY: CardSet = new Set()

export function suit(card: Card): string {
  return card[0]
}

/** 0 for a two, 12 for an ace. */
export function rank(card: Card): number {
  return RANKS.indexOf(card[1])
}

export function cardKey(card: Card): number {
  return SUITS.indexOf(card[0]) * 13 + RANKS.indexOf(card[1])
}

/** Cards in canonical order: clubs to spades, two to ace. */
export function ordered(cards: Iterable<Card>): Card[] {
  return [...cards].sort((a, b) => cardKey(a) - cardKey(b))
}

export function nextSeat(seat: Seat, step = 1): Seat {
  return SEATS[(SEATS.indexOf(seat) + step) % 4]
}

export function partner(seat: Seat): Seat {
  return nextSeat(seat, 2)
}

export function side(seat: Seat): string {
  return seat === 'N' || seat === 'S' ? 'NS' : 'EW'
}

// --- the random number generator -------------------------------------------------

// Built with BigInt() rather than written as `1n` literals, which a consumer
// targeting below ES2020 cannot compile.
const big = (x: number | string) => BigInt(x)
const MASK = (big(1) << big(64)) - big(1)
const GAMMA = big('0x9e3779b97f4a7c15')
const MUL1 = big('0xbf58476d1ce4e5b9')
const MUL2 = big('0x94d049bb133111eb')
const S30 = big(30)
const S27 = big(27)
const S31 = big(31)

/** SplitMix64, identical to `core/rng.py`: the same seed draws the same numbers. */
export class Rng {
  state: bigint

  constructor(seed: bigint | number | string) {
    this.state = BigInt(seed) & MASK
  }

  nextU64(): bigint {
    this.state = (this.state + GAMMA) & MASK
    let z = this.state
    z = ((z ^ (z >> S30)) * MUL1) & MASK
    z = ((z ^ (z >> S27)) * MUL2) & MASK
    return z ^ (z >> S31)
  }

  /** An integer in `[0, n)`, as `nextU64() % n`. */
  below(n: number): number {
    if (n <= 0) throw new RangeError('below() needs a positive bound')
    return Number(this.nextU64() % BigInt(n))
  }

  /** Fisher-Yates, from the last element down. */
  shuffle<T>(xs: T[]): void {
    for (let i = xs.length - 1; i > 0; i--) {
      const j = this.below(i + 1)
      const t = xs[i]
      xs[i] = xs[j]
      xs[j] = t
    }
  }

  choice<T>(xs: readonly T[]): T {
    return xs[this.below(xs.length)]
  }

  /** An independent generator seeded from this one's next draw. */
  fork(): Rng {
    return new Rng(this.nextU64())
  }
}

/** The order a board's hands are dealt in, and its dealer is picked from. */
export const BOARD_SEATS = 'WNES'

/** Floats in `[0, 1)`: mulberry32. */
function mulberry32(seed: number): () => number {
  let a = seed >>> 0
  return () => {
    a = (a + 0x6d2b79f5) >>> 0
    let t = a
    t = Math.imul(t ^ (t >>> 15), t | 1)
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61)
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296
  }
}

/**
 * The dealer and hands a seed names on the website (a practice link, a
 * table's board). mulberry32 from the seed shuffles the deck in `DECK` order,
 * Fisher-Yates from the last card; West takes the first 13, then North, East
 * and South. The dealer is `BOARD_SEATS[seed % 4]`.
 */
export function dealBoard(seed: number): { dealer: Seat; hands: Record<Seat, Card[]> } {
  const deck = [...DECK]
  const rng = mulberry32(seed)
  for (let i = deck.length - 1; i > 0; i--) {
    const j = Math.floor(rng() * (i + 1))
    const t = deck[i]
    deck[i] = deck[j]
    deck[j] = t
  }
  const hands: Record<Seat, Card[]> = {}
  ;[...BOARD_SEATS].forEach((s, i) => {
    hands[s] = ordered(deck.slice(13 * i, 13 * i + 13))
  })
  return { dealer: BOARD_SEATS[(seed >>> 0) % 4], hands }
}

/** Shuffle the deck in `DECK` order and give 13 cards to each seat, N first. */
export function randomDeal(rng: Rng): Record<Seat, Card[]> {
  const deck = [...DECK]
  rng.shuffle(deck)
  const out: Record<Seat, Card[]> = {}
  ;[...SEATS].forEach((s, i) => {
    out[s] = ordered(deck.slice(13 * i, 13 * i + 13))
  })
  return out
}

// --- the laws of play ------------------------------------------------------------

export type Visibility = 'seat' | 'all'

export class PlayError extends Error {}

export type ContractJson = { level: number; denom: string; declarer: Seat; doubled?: number }

export class Contract {
  level: number
  denom: string
  declarer: Seat
  /** 0 undoubled, 1 doubled, 2 redoubled. */
  doubled: number

  constructor(level: number, denom: string, declarer: Seat, doubled = 0) {
    if (!(level >= 1 && level <= 7) || !DENOMS.includes(denom) || !SEATS.includes(declarer)) {
      throw new RangeError(`not a contract: ${level}${denom} by ${declarer}`)
    }
    this.level = level
    this.denom = denom
    this.declarer = declarer
    this.doubled = doubled
  }

  get trump(): string | null {
    return this.denom === 'N' ? null : this.denom
  }

  get dummy(): Seat {
    return partner(this.declarer)
  }

  /** Who makes the opening lead: declarer's left-hand opponent. */
  get leader(): Seat {
    return nextSeat(this.declarer)
  }

  get tricksNeeded(): number {
    return this.level + 6
  }

  toJson(): ContractJson {
    return { level: this.level, denom: this.denom, declarer: this.declarer, doubled: this.doubled }
  }

  static fromJson(d: ContractJson): Contract {
    return new Contract(d.level, d.denom, d.declarer, d.doubled ?? 0)
  }
}

/** Does `card` beat `best`, the card currently winning a trick? */
export function beats(card: Card, best: Card, trump: string | null): boolean {
  if (suit(card) === suit(best)) return rank(card) > rank(best)
  return suit(card) === trump
}

export type TrickJson = { leader: Seat; cards: Card[] }

export class Trick {
  leader: Seat
  cards: readonly Card[]

  constructor(leader: Seat, cards: readonly Card[] = []) {
    this.leader = leader
    this.cards = cards
  }

  /** The seat that played the `i`th card of this trick. */
  seatOf(i: number): Seat {
    return nextSeat(this.leader, i)
  }

  /** The suit led, or null before the first card. */
  get led(): string | null {
    return this.cards.length ? suit(this.cards[0]) : null
  }

  get complete(): boolean {
    return this.cards.length === 4
  }

  get nextToPlay(): Seat {
    return nextSeat(this.leader, this.cards.length)
  }

  /** [seat, card] currently winning, or null before the first card. */
  winner(trump: string | null): [Seat, Card] | null {
    if (!this.cards.length) return null
    let best = 0
    for (let i = 1; i < this.cards.length; i++) {
      if (beats(this.cards[i], this.cards[best], trump)) best = i
    }
    return [this.seatOf(best), this.cards[best]]
  }

  toJson(): TrickJson {
    return { leader: this.leader, cards: [...this.cards] }
  }

  static fromJson(d: TrickJson): Trick {
    return new Trick(d.leader, d.cards)
  }
}

/** The cards a player holding `holding` may play to a trick led in `led`. */
export function legalFrom(holding: Iterable<Card>, led: string | null): Card[] {
  const cards = ordered(holding)
  if (led !== null) {
    const following = cards.filter((c) => suit(c) === led)
    if (following.length) return following
  }
  return cards
}

export type ViewJson = {
  contract: ContractJson
  toPlay: Seat
  player: Seat
  visibility: Visibility
  hands: Record<Seat, Card[]>
  tricks: TrickJson[]
  current: TrickJson
  declarerTricks: number
  defenderTricks: number
}

/**
 * What one player knows at their turn: everything a strategy may read.
 * `hands` holds the remaining cards of exactly the seats this view may see.
 * `toPlay` is the seat whose card is next; `player` is who chooses it, which is
 * declarer when it is dummy's turn.
 */
export class View {
  contract: Contract
  toPlay: Seat
  player: Seat
  visibility: Visibility
  hands: Record<Seat, readonly Card[]>
  tricks: readonly Trick[]
  current: Trick
  declarerTricks: number
  defenderTricks: number

  constructor(
    contract: Contract,
    toPlay: Seat,
    player: Seat,
    visibility: Visibility,
    hands: Record<Seat, readonly Card[]>,
    tricks: readonly Trick[],
    current: Trick,
    declarerTricks: number,
    defenderTricks: number,
  ) {
    this.contract = contract
    this.toPlay = toPlay
    this.player = player
    this.visibility = visibility
    this.hands = hands
    this.tricks = tricks
    this.current = current
    this.declarerTricks = declarerTricks
    this.defenderTricks = defenderTricks
  }

  get trump(): string | null {
    return this.contract.trump
  }

  /** The cards of the seat to play. */
  get hand(): readonly Card[] {
    return this.hands[this.toPlay]
  }

  legal(): Card[] {
    return legalFrom(this.hand, this.current.led)
  }

  /** Every [seat, card] played so far, in order, the current trick last. */
  played(): [Seat, Card][] {
    const out: [Seat, Card][] = []
    for (const t of [...this.tricks, this.current]) {
      t.cards.forEach((c, i) => out.push([t.seatOf(i), c]))
    }
    return out
  }

  toJson(): ViewJson {
    const hands: Record<Seat, Card[]> = {}
    for (const [s, h] of Object.entries(this.hands)) hands[s] = [...h]
    return {
      contract: this.contract.toJson(),
      toPlay: this.toPlay,
      player: this.player,
      visibility: this.visibility,
      hands,
      tricks: this.tricks.map((t) => t.toJson()),
      current: this.current.toJson(),
      declarerTricks: this.declarerTricks,
      defenderTricks: this.defenderTricks,
    }
  }

  static fromJson(d: ViewJson): View {
    return new View(
      Contract.fromJson(d.contract),
      d.toPlay,
      d.player,
      d.visibility,
      { ...d.hands },
      d.tricks.map(Trick.fromJson),
      Trick.fromJson(d.current),
      d.declarerTricks,
      d.defenderTricks,
    )
  }
}

export type TableLog = { deal: Record<Seat, Card[]>; contract: ContractJson; plays: Card[] }

/** One deal being played: the true hands and the cards played so far. */
export class Table {
  deal: Record<Seat, readonly Card[]>
  contract: Contract
  remaining: Record<Seat, Set<Card>>
  tricks: Trick[]
  /** The seat that won each trick in `tricks`. */
  winners: Seat[]
  /** How many of `tricks` declarer's side won. */
  declarerWon: number
  current: Trick
  plays: Card[]

  constructor(deal: Record<Seat, readonly Card[]>, contract: Contract) {
    const seats = Object.keys(deal)
    if (seats.length !== 4 || ![...SEATS].every((s) => deal[s]?.length === 13)) {
      throw new RangeError('a deal is 13 cards for each of N, E, S, W')
    }
    if (new Set([...SEATS].flatMap((s) => deal[s])).size !== 52) {
      throw new RangeError('a deal holds each of the 52 cards once')
    }
    this.deal = deal
    this.contract = contract
    this.remaining = {}
    for (const s of SEATS) this.remaining[s] = new Set(deal[s])
    this.tricks = []
    this.winners = []
    this.declarerWon = 0
    this.current = new Trick(contract.leader)
    this.plays = []
  }

  get done(): boolean {
    return this.tricks.length === 13
  }

  get toPlay(): Seat {
    return this.current.nextToPlay
  }

  /** Who chooses the next card: declarer plays dummy's cards. */
  get player(): Seat {
    const seat = this.toPlay
    return seat === this.contract.dummy ? this.contract.declarer : seat
  }

  get dummyExposed(): boolean {
    return this.plays.length > 0
  }

  legal(): Card[] {
    return legalFrom(this.remaining[this.toPlay], this.current.led)
  }

  /** Tricks won so far by `declarer`'s side or the `defenders`. */
  wonBy(which: 'declarer' | 'defenders'): number {
    return which === 'declarer' ? this.declarerWon : this.tricks.length - this.declarerWon
  }

  /** Take back the last card played. */
  undo(): void {
    if (!this.plays.length) throw new PlayError('no card has been played')
    if (!this.current.cards.length) {
      this.current = this.tricks.pop()!
      if (side(this.winners.pop()!) === side(this.contract.declarer)) this.declarerWon--
    }
    const card = this.plays.pop()!
    this.remaining[this.current.seatOf(this.current.cards.length - 1)].add(card)
    this.current = new Trick(this.current.leader, this.current.cards.slice(0, -1))
  }

  apply(card: Card): void {
    if (this.done) throw new PlayError('all 13 tricks have been played')
    if (!this.remaining[this.toPlay].has(card)) {
      throw new PlayError(`${this.toPlay} does not hold ${card}`)
    }
    if (!this.legal().includes(card)) {
      throw new PlayError(`${this.toPlay} must follow to ${this.current.led}`)
    }
    this.remaining[this.toPlay].delete(card)
    this.plays.push(card)
    this.current = new Trick(this.current.leader, [...this.current.cards, card])
    if (this.current.complete) {
      const winner = this.current.winner(this.contract.trump)![0]
      this.tricks.push(this.current)
      this.winners.push(winner)
      if (side(winner) === side(this.contract.declarer)) this.declarerWon++
      this.current = new Trick(winner)
    }
  }

  /** The view of `player`, who must be the one to choose the next card. */
  view(player: Seat, visibility: Visibility = 'seat'): View {
    if (this.done) throw new PlayError('all 13 tricks have been played')
    if (player !== this.player) throw new PlayError(`it is ${this.player}'s turn, not ${player}'s`)
    return this.seenBy(player, this.toPlay, visibility)
  }

  /** What `player` sees now, as if `toPlay` were the seat to play. */
  seenBy(player: Seat, toPlay: Seat, visibility: Visibility): View {
    let seen: Set<Seat>
    if (visibility === 'all') {
      seen = new Set(SEATS)
    } else {
      seen = new Set([player, toPlay])
      if (this.dummyExposed) seen.add(this.contract.dummy)
    }
    const hands: Record<Seat, Card[]> = {}
    for (const s of SEATS) if (seen.has(s)) hands[s] = ordered(this.remaining[s])
    return new View(
      this.contract,
      toPlay,
      player,
      visibility,
      hands,
      [...this.tricks],
      this.current,
      this.wonBy('declarer'),
      this.wonBy('defenders'),
    )
  }

  toLog(): TableLog {
    const deal: Record<Seat, Card[]> = {}
    for (const s of SEATS) deal[s] = [...this.deal[s]]
    return { deal, contract: this.contract.toJson(), plays: [...this.plays] }
  }

  /**
   * A table in the position `view` shows, holding `hands` (by default the
   * view's own, which must be all four) as the seats' remaining cards.
   */
  static at(view: View, hands?: Record<Seat, readonly Card[]>): Table {
    const h = hands ?? view.hands
    if (![...SEATS].every((s) => s in h)) {
      throw new RangeError('rebuilding a table needs all four hands')
    }
    const deal: Record<Seat, Card[]> = {}
    for (const s of SEATS) deal[s] = [...h[s]]
    const played = view.played()
    for (const [seat, card] of played) deal[seat].push(card)
    const sorted: Record<Seat, Card[]> = {}
    for (const s of SEATS) sorted[s] = ordered(deal[s])
    const table = new Table(sorted, view.contract)
    for (const [, card] of played) table.apply(card)
    return table
  }

  static fromLog(log: TableLog): Table {
    const table = new Table(log.deal, Contract.fromJson(log.contract))
    for (const card of log.plays) table.apply(card)
    return table
  }
}

// --- facts -----------------------------------------------------------------------

export type Cell = { role: string; position: number; denom: string; opening: boolean }

/** This turn's value of every attribute an `on` clause constrains. */
export function situation(view: View): Cell {
  const declaring = side(view.player) === side(view.contract.declarer)
  const position = view.current.cards.length + 1
  return {
    role: declaring ? 'declarer' : 'defender',
    position,
    denom: view.trump === null ? 'notrump' : 'trumps',
    opening: !view.tricks.length && position === 1,
  }
}

export const seatWords: Record<string, (v: View) => Seat> = {
  me: (v) => v.player,
  partner: (v) => partner(v.player),
  lho: (v) => nextSeat(v.player),
  rho: (v) => nextSeat(v.player, 3),
  declarer: (v) => v.contract.declarer,
  dummy: (v) => v.contract.dummy,
}

function opponents(view: View): [Seat, Seat] {
  return [nextSeat(view.player), nextSeat(view.player, 3)]
}

/** The suits each seat has shown out of, by failing to follow. */
export function voids(view: View): Record<Seat, Set<string>> {
  const out: Record<Seat, Set<string>> = {}
  for (const s of SEATS) out[s] = new Set()
  for (const t of [...view.tricks, view.current]) {
    for (let i = 1; i < t.cards.length; i++) {
      if (suit(t.cards[i]) !== t.led) out[t.seatOf(i)].add(t.led!)
    }
  }
  return out
}

/** Cards not yet played and in no hand this view shows. */
export function unseen(view: View): CardSet {
  const gone = new Set<Card>()
  for (const [, c] of view.played()) gone.add(c)
  for (const h of Object.values(view.hands)) for (const c of h) gone.add(c)
  return new Set(DECK.filter((c) => !gone.has(c)))
}

/**
 * The cards `seat` may hold: its hand if the view shows it, otherwise the
 * unseen cards of every suit it has not shown out of.
 */
export function couldHold(view: View, seat: Seat): CardSet {
  if (seat in view.hands) return new Set(view.hands[seat])
  const shownOut = voids(view)[seat]
  return new Set([...unseen(view)].filter((c) => !shownOut.has(suit(c))))
}

function visible(view: View, seat: Seat): CardSet {
  return new Set(view.hands[seat] ?? [])
}

function union(...sets: CardSet[]): CardSet {
  const out = new Set<Card>()
  for (const s of sets) for (const c of s) out.add(c)
  return out
}

export const sets: Record<string, (v: View) => CardSet> = {
  legal: (v) => new Set(v.legal()),
  hand: (v) => new Set(v.hand),
  dummy: (v) => visible(v, v.contract.dummy),
  played: (v) => new Set(v.played().map(([, c]) => c)),
  unseen,
  trick: (v) => new Set(v.current.cards),
  winner: (v) => {
    const w = v.current.winner(v.trump)
    return w ? new Set([w[1]]) : new Set()
  },
  'led-card': (v) => new Set(v.current.cards.slice(0, 1)),
  ours: (v) => union(visible(v, v.player), visible(v, partner(v.player))),
  theirs: (v) => union(...opponents(v).map((s) => visible(v, s))),
}

function discards(view: View, seat: Seat): CardSet {
  const out = new Set<Card>()
  for (const t of [...view.tricks, view.current]) {
    for (let i = 1; i < t.cards.length; i++) {
      const s = suit(t.cards[i])
      if (t.seatOf(i) === seat && s !== t.led && s !== view.trump) out.add(t.cards[i])
    }
  }
  return out
}

/** Sets of cards that belong to one seat: `played-by partner`. */
export const seatSets: Record<string, (v: View, seat: Seat) => CardSet> = {
  // Its hand if the view shows it, otherwise the unseen cards of every suit it
  // has not shown out of.
  possible: couldHold,
  'played-by': (v, seat) => new Set(v.played().filter(([s]) => s === seat).map(([, c]) => c)),
  // The cards it played first to a trick.
  'led-by': (v, seat) => {
    const leads = [...v.tricks, v.current].filter((t) => t.cards.length && t.leader === seat)
    return new Set(leads.map((t) => t.cards[0]))
  },
  // The cards it played to a trick of another suit, other than trumps.
  'discarded-by': discards,
}

/** The cards that head a run of at least `n` consecutive ranks in `cards`. */
export function heading(cards: CardSet, n: number): CardSet {
  const out = new Set<Card>()
  for (const c of cards) {
    const i = rank(c)
    if (i - n + 1 < 0) continue
    let run = true
    for (let j = i - n + 1; j < i; j++) {
      if (!cards.has(suit(c) + RANKS[j])) {
        run = false
        break
      }
    }
    if (run) out.add(c)
  }
  return out
}

/**
 * The cards that are the highest of their suit still unplayed, wherever the
 * other cards are: in a hand the view shows, or unseen.
 */
export function masters(view: View, cards: CardSet): CardSet {
  const out = union(unseen(view), ...Object.values(view.hands).map((h) => new Set(h)))
  return new Set(
    [...cards].filter((c) => [...out].every((d) => suit(d) !== suit(c) || rank(d) <= rank(c))),
  )
}

/** The cards that would win the trick so far if played now. None when leading. */
export function winning(view: View, cards: CardSet): CardSet {
  const w = view.current.winner(view.trump)
  return new Set([...cards].filter((c) => w !== null && beats(c, w[1], view.trump)))
}

export const filters: Record<string, (v: View, cards: CardSet) => CardSet> = {
  honours: (_v, cs) => new Set([...cs].filter((c) => HONOURS.includes(c[1]))),
  masters,
  winning,
}

export function inSuit(cards: CardSet, s: string | null): CardSet {
  return new Set([...cards].filter((c) => suit(c) === s))
}

export function notInSuit(cards: CardSet, s: string | null): CardSet {
  return new Set([...cards].filter((c) => suit(c) !== s))
}

/** Cards higher than every card of their own suit in `other`. */
export function above(cards: CardSet, other: CardSet): CardSet {
  return new Set(
    [...cards].filter((c) => [...other].every((d) => suit(d) !== suit(c) || rank(d) < rank(c))),
  )
}

/** Cards lower than every card of their own suit in `other`. */
export function below(cards: CardSet, other: CardSet): CardSet {
  return new Set(
    [...cards].filter((c) => [...other].every((d) => suit(d) !== suit(c) || rank(d) > rank(c))),
  )
}

export function without(cards: CardSet, other: CardSet): CardSet {
  return new Set([...cards].filter((c) => !other.has(c)))
}

/**
 * The `n`th highest or lowest card, ranked by rank and then suit; or the `n`th
 * earliest or latest played, of those that have been played.
 */
export function picked(
  view: View,
  cards: CardSet,
  which: 'highest' | 'lowest' | 'earliest' | 'latest',
  n: number,
): CardSet {
  let order: Card[]
  if (which === 'earliest' || which === 'latest') {
    order = view.played().map(([, c]) => c).filter((c) => cards.has(c))
    if (which === 'latest') order.reverse()
  } else {
    const key = (c: Card) => rank(c) * 4 + SUITS.indexOf(suit(c))
    order = [...cards].sort((a, b) => key(a) - key(b))
    if (which === 'highest') order.reverse()
  }
  return order.length >= n ? new Set([order[n - 1]]) : new Set()
}

/**
 * The longest or shortest suit in `hand` that holds a card; equal lengths go
 * to the higher-ranking suit.
 */
function byLength(view: View, longest: boolean, sideOnly: boolean): string | null {
  const lengths: Record<string, number> = {}
  for (const s of SUITS) lengths[s] = view.hand.filter((c) => suit(c) === s).length
  const pool = [...SUITS].filter((s) => lengths[s] && !(sideOnly && s === view.trump))
  if (!pool.length) return null
  const key = (s: string) => (longest ? lengths[s] : -lengths[s]) * 4 + SUITS.indexOf(s)
  return pool.reduce((best, s) => (key(s) > key(best) ? s : best))
}

export const suits: Record<string, (v: View) => string | null> = {
  led: (v) => v.current.led,
  trumps: (v) => v.trump,
  longest: (v) => byLength(v, true, false),
  shortest: (v) => byLength(v, false, false),
  'longest-side': (v) => byLength(v, true, true),
  'shortest-side': (v) => byLength(v, false, true),
  spades: () => 'S',
  hearts: () => 'H',
  diamonds: () => 'D',
  clubs: () => 'C',
}

/** The suit of the highest card of `cards` in canonical order, or null. */
export function suitOf(cards: CardSet): string | null {
  if (!cards.size) return null
  return suit([...cards].reduce((best, c) => (cardKey(c) > cardKey(best) ? c : best)))
}

/** 2 for a two up to 14 for an ace, of the highest card; 0 when there is none. */
export function rankOf(cards: CardSet): number {
  let best = 0
  for (const c of cards) best = Math.max(best, rank(c) + 2)
  return best
}

function ours(view: View, seat: Seat): boolean {
  return side(seat) === side(view.player)
}

function tricksFor(view: View, us: boolean): number {
  const declaring = side(view.player) === side(view.contract.declarer)
  return declaring === us ? view.declarerTricks : view.defenderTricks
}

export const numbers: Record<string, (v: View) => number> = {
  'tricks-for-us': (v) => tricksFor(v, true),
  'tricks-for-them': (v) => tricksFor(v, false),
  'tricks-needed': (v) =>
    ours(v, v.contract.declarer) ? v.contract.tricksNeeded : 14 - v.contract.tricksNeeded,
  'tricks-left': (v) => 13 - v.tricks.length,
  trick: (v) => v.tricks.length + 1,
}

function winnerSeat(view: View): Seat | null {
  const w = view.current.winner(view.trump)
  return w ? w[0] : null
}

export const conditions: Record<string, (v: View) => boolean> = {
  'partner-winning': (v) => winnerSeat(v) === partner(v.toPlay),
  'opponents-winning': (v) => {
    const w = winnerSeat(v)
    return w !== null && side(w) !== side(v.toPlay)
  },
}

/**
 * One full set of remaining hands consistent with what the view shows: the
 * seen hands kept, the unseen cards dealt to the hidden seats, never a suit a
 * seat has shown out of. Draws from `rng` exactly as `facts.sample_deal` does.
 */
export function sampleDeal(view: View, rng: Rng, attempts = 1000): Record<Seat, readonly Card[]> {
  const hidden = [...SEATS].filter((s) => !(s in view.hands))
  if (!hidden.length) return { ...view.hands }
  const played = view.played()
  const cardsUnseen = ordered(unseen(view))
  const room0: Record<Seat, number> = {}
  for (const s of hidden) room0[s] = 13 - played.filter(([p]) => p === s).length
  const shownOut = voids(view)
  const homesOf = (c: Card) => hidden.filter((s) => !shownOut[s].has(suit(c))).length

  for (let attempt = 0; attempt < attempts; attempt++) {
    const cards = [...cardsUnseen]
    rng.shuffle(cards)
    // The cards with the fewest possible homes first, so a void cannot be left
    // holding the last free slot. Array sort is stable, like Python's.
    cards.sort((a, b) => homesOf(a) - homesOf(b))
    const room = { ...room0 }
    const out: Record<Seat, Card[]> = {}
    for (const s of hidden) out[s] = []
    let dealt = true
    for (const c of cards) {
      const homes = hidden.filter((s) => room[s] && !shownOut[s].has(suit(c)))
      if (!homes.length) {
        dealt = false
        break
      }
      let pick = rng.below(homes.reduce((n, s) => n + room[s], 0))
      for (const s of homes) {
        pick -= room[s]
        if (pick < 0) {
          out[s].push(c)
          room[s] -= 1
          break
        }
      }
    }
    if (dealt) {
      const hands: Record<Seat, readonly Card[]> = { ...view.hands }
      for (const s of hidden) hands[s] = ordered(out[s])
      return hands
    }
  }
  throw new Error('no deal is consistent with this view')
}

// --- what compiled strategies call -------------------------------------------------

export type Decision = {
  card: Card
  /** The rule that decided, as `file:line`, and its `why`. */
  at: string
  why: string
  /** The legal cards the rule named. */
  candidates: Card[]
  /** Each candidate's number, when the rule judged them. */
  values: Record<Card, number>
}

/** Where a look-ahead stops, and the imagined table the view was taken from. */
export type Ctx = { horizon: number | null; table: Table | null }

export const TOP: Ctx = { horizon: null, table: null }

export type Choose = (view: View, rng: Rng, ctx?: Ctx) => Decision

/** A compiled strategy module. */
export type Strategy = {
  id: string
  name: string
  summary: string
  visibility: Visibility
  choose: Choose
}

export function checkVisibility(view: View, visibility: Visibility, id: string): void {
  if (view.visibility !== visibility) {
    throw new Error(`${id} plays from a ${visibility} view, given ${view.visibility}`)
  }
}

/** The legal cards among those a rule names, in canonical order. */
export function candidates(named: CardSet, legal: CardSet): Card[] {
  return ordered([...named].filter((c) => legal.has(c)))
}

/** Play one of a rule's candidates: at random, or the best by `judge`. */
export function decide(
  cands: Card[],
  rng: Rng,
  direction: 'maximizing' | 'minimizing' | null,
  judge: ((card: Card) => number) | null,
  at: string,
  why: string,
): Decision {
  const values: Record<Card, number> = {}
  let pool = cands
  if (direction !== null && judge !== null) {
    for (const c of cands) values[c] = judge(c)
    const all = cands.map((c) => values[c])
    const target = direction === 'maximizing' ? Math.max(...all) : Math.min(...all)
    pool = cands.filter((c) => values[c] === target)
  }
  return { card: pool[rng.below(pool.length)], at, why, candidates: cands, values }
}

export type LookAhead = {
  /** The strategy every seat plays on with, and what it is shown. */
  choose: Choose
  visibility: Visibility
  /** Tricks beyond the current one; null plays to the end of the hand. */
  tricks: number | null
  /** Deals of the unseen cards to imagine; null to play on the real position. */
  deals: number | null
}

/**
 * Judge `card` by playing it on imagined tables and letting every seat play on
 * with the look-ahead's strategy, then reading `measure` from the judging
 * player's side. The same procedure, and the same draws, as `Bot._judge`.
 */
export function lookAhead(
  view: View,
  card: Card,
  rng: Rng,
  ctx: Ctx,
  ahead: LookAhead,
  measure: (v: View, it: CardSet) => number,
): number {
  let worlds: Table[]
  if (ahead.deals !== null) {
    worlds = []
    for (let i = 0; i < ahead.deals; i++) worlds.push(Table.at(view, sampleDeal(view, rng)))
  } else {
    worlds = [ctx.table ?? Table.at(view)]
  }
  const it = new Set([card])
  let total = 0
  for (const t of worlds) {
    const start = t.plays.length
    // The end of the current trick, then as many more as the rule says.
    let stop = start - t.current.cards.length + 4
    stop = ahead.tricks === null ? 52 : stop + 4 * ahead.tricks
    if (ctx.horizon !== null) stop = Math.min(stop, ctx.horizon)
    t.apply(card)
    const inner: Ctx = { horizon: stop, table: t }
    while (t.plays.length < stop) {
      t.apply(ahead.choose(t.view(t.player, ahead.visibility), rng, inner).card)
    }
    total += measure(t.seenBy(view.player, view.toPlay, 'all'), it)
    while (t.plays.length > start) t.undo()
  }
  return total / worlds.length
}

/** Play a whole hand: `choose` for each seat that chooses (dummy's never asked). */
export function playOut(table: Table, seats: Record<Seat, { strategy: Strategy; rng: Rng }>): Table {
  while (!table.done) {
    const { strategy, rng } = seats[table.player]
    table.apply(strategy.choose(table.view(table.player, strategy.visibility), rng).card)
  }
  return table
}
