// The TypeScript runtime for bidding: the rules of bridge a website needs to
// bid by a compiled system, the twin of the Python reader and held to it by
// the conformance cases `python -m bidreader.runtime` writes:
//
//   bidreader/when.py              a hand's facts and valuations (length,
//                                  short-suit and support points, the rule of
//                                  20, top, ak, side-ak), and whether it meets
//                                  a `when`
//   bridgetypes/calls.py           calls and their order
//   bridgetypes/auction.py         legal calls, the end of the auction, the
//                                  contract and its declarer
//   bridgetypes/contract.py        the contract, and its result: `made`,
//                                  `made, +1`, `down 2`
//
// In: cards as two-character strings, suit then rank (`SA`, `HT`, `C2`); calls
// as `CallJson` objects (`{ kind: 'bid', level: 1, strain: 'H' }`) or path
// segments (`1H`, `P`, `X`, `XX`); an auction as its dealer and calls.
// Out: plain values. For example
//
//   matches(handOf(cards), { hcp: { min: 15, max: 17 }, shortness: { min: 2 } })
//   contractOf({ dealer: 'N', calls: [bid(1, 'N'), PASS, PASS, PASS] })
//     → { level: 1, denom: 'N', declarer: 'N', doubled: 0 }

// --- seats, suits, calls -------------------------------------------------------

export type Seat = 'N' | 'E' | 'S' | 'W'
export type Suit = 'C' | 'D' | 'H' | 'S'
export type Strain = Suit | 'N'
export type Level = 1 | 2 | 3 | 4 | 5 | 6 | 7

/** Clockwise from North: the order calls and cards go round. */
export const SEATS: readonly Seat[] = ['N', 'E', 'S', 'W']
/** Clubs first: the order of a shape. */
export const SUITS: readonly Suit[] = ['C', 'D', 'H', 'S']
/** Lowest first: the order of bids at one level. */
export const STRAINS: readonly Strain[] = ['C', 'D', 'H', 'S', 'N']
export const LEVELS: readonly Level[] = [1, 2, 3, 4, 5, 6, 7]

/** The seat `step` places clockwise from `seat`. */
export function seatAfter(seat: Seat, step = 1): Seat {
  return SEATS[(SEATS.indexOf(seat) + step) % 4]
}

/** `NS` or `EW`. */
export function sideOf(seat: Seat): 'NS' | 'EW' {
  return seat === 'N' || seat === 'S' ? 'NS' : 'EW'
}

export type Bid = { kind: 'bid'; level: Level; strain: Strain }
export type Call = Bid | { kind: 'pass' } | { kind: 'double' } | { kind: 'redouble' }

export const PASS: Call = { kind: 'pass' }
export const DOUBLE: Call = { kind: 'double' }
export const REDOUBLE: Call = { kind: 'redouble' }

export function bid(level: Level, strain: Strain): Bid {
  return { kind: 'bid', level, strain }
}

/** Order among bids: 1C is 0, 7N is 34. */
export function bidRank(b: Bid): number {
  return (b.level - 1) * 5 + STRAINS.indexOf(b.strain)
}

/** Every bid, lowest first: 1C to 7N. */
export const ALL_BIDS: readonly Bid[] = LEVELS.flatMap((l) => STRAINS.map((s) => bid(l, s)))

/** A call's spelling in an auction path: `1C`, `3N`, `P`, `X`, `XX`. */
export function segment(call: Call): string {
  switch (call.kind) {
    case 'bid':
      return `${call.level}${call.strain}`
    case 'pass':
      return 'P'
    case 'double':
      return 'X'
    case 'redouble':
      return 'XX'
  }
}

/** The call a segment spells; `1NT` is read as `1N`. */
export function parseCall(text: string): Call {
  if (text === 'P') return PASS
  if (text === 'X') return DOUBLE
  if (text === 'XX') return REDOUBLE
  const m = /^([1-7])(C|D|H|S|N|NT)$/i.exec(text)
  if (!m) throw new RangeError(`not a call: ${JSON.stringify(text)}`)
  return bid(Number(m[1]) as Level, m[2][0].toUpperCase() as Strain)
}

export function callsEqual(a: Call, b: Call): boolean {
  return segment(a) === segment(b)
}

// --- the auction ---------------------------------------------------------------

/** A sequence of calls, the first by `dealer`, the rest going clockwise. */
export type Auction = { dealer: Seat; calls: Call[] }

/** Who makes call `i` (0 is the dealer's). */
export function seatOf(auction: Auction, i: number): Seat {
  return seatAfter(auction.dealer, i)
}

/** Who calls next. */
export function nextSeat(auction: Auction): Seat {
  return seatOf(auction, auction.calls.length)
}

/** The standing bid, who made it, and its index; null before any bid. */
export function lastBid(auction: Auction): { bid: Bid; seat: Seat; index: number } | null {
  for (let i = auction.calls.length - 1; i >= 0; i--) {
    const c = auction.calls[i]
    if (c.kind === 'bid') return { bid: c, seat: seatOf(auction, i), index: i }
  }
  return null
}

/** Whether the standing bid is undoubled (0), doubled (1) or redoubled (2). */
export function doubledState(auction: Auction): 0 | 1 | 2 {
  let state: 0 | 1 | 2 = 0
  for (const c of auction.calls) {
    if (c.kind === 'bid') state = 0
    else if (c.kind === 'double') state = 1
    else if (c.kind === 'redouble') state = 2
  }
  return state
}

/** The first of the side that made the standing bid to name its strain; null
 * before any bid. */
export function declarer(auction: Auction): Seat | null {
  const last = lastBid(auction)
  if (last === null) return null
  const side = sideOf(last.seat)
  for (let i = 0; i <= last.index; i++) {
    const c = auction.calls[i]
    const seat = seatOf(auction, i)
    if (c.kind === 'bid' && c.strain === last.bid.strain && sideOf(seat) === side) return seat
  }
  return last.seat
}

/** Passes since the last call that was not one. */
function trailingPasses(auction: Auction): number {
  let n = 0
  for (let i = auction.calls.length - 1; i >= 0 && auction.calls[i].kind === 'pass'; i--) n++
  return n
}

/** Three passes after a bid, or four passes from the start. */
export function finished(auction: Auction): boolean {
  const n = auction.calls.length
  if (n < 4) return false
  const passes = trailingPasses(auction)
  if (passes >= 3 && auction.calls.slice(0, n - 3).some((c) => c.kind === 'bid')) return true
  return n === 4 && passes === 4
}

/**
 * The laws: a bid must outrank the standing bid; a double acts only on an
 * opponent's undoubled bid; a redouble only on an opponent's double of our
 * bid; pass is always legal. Nothing is legal once the auction is over.
 */
export function isLegal(auction: Auction, call: Call): boolean {
  if (finished(auction)) return false
  const standing = lastBid(auction)
  if (call.kind === 'pass') return true
  if (call.kind === 'bid') return standing === null || bidRank(call) > bidRank(standing.bid)
  if (standing === null) return false
  const ours = sideOf(standing.seat) === sideOf(nextSeat(auction))
  const dbl = doubledState(auction)
  if (call.kind === 'double') return !ours && dbl === 0
  return ours && dbl === 1
}

/** Every legal call, in order: Pass, X, XX, then bids lowest first. */
export function legalCalls(auction: Auction): Call[] {
  if (finished(auction)) return []
  return [PASS, DOUBLE, REDOUBLE, ...ALL_BIDS].filter((c) => isLegal(auction, c))
}

/** A contract as bridgetypes' `ContractJson` writes it. */
export type Contract = { level: Level; denom: Strain; declarer: Seat; doubled: 0 | 1 | 2 }

/** The standing bid, doubled as it stands, played by `declarer`; null before any
 * bid, and when the auction is passed out. */
export function contractOf(auction: Auction): Contract | null {
  const last = lastBid(auction)
  const by = declarer(auction)
  if (last === null || by === null) return null
  return { level: last.bid.level, denom: last.bid.strain, declarer: by, doubled: doubledState(auction) }
}

// --- the result ----------------------------------------------------------------

/** How `contract` went for declarer, who took `tricks`: `made`, `made, +1`,
 * `down 2`. */
export function result(contract: { level: number }, tricks: number): string {
  const over = tricks - (contract.level + 6)
  return over === 0 ? 'made' : over > 0 ? `made, +${over}` : `down ${-over}`
}

// --- hands ---------------------------------------------------------------------

/** Every fact a `when` reads from a hand. */
export type Hand = {
  hcp: number
  length: Record<Suit, number>
  aces: number
  kings: number
  /** Per suit, how many of its ace, king and queen. */
  top: Record<Suit, number>
  /** Per suit, how many of its ace and king. */
  ak: Record<Suit, number>
}

const HCP: Record<string, number> = { A: 4, K: 3, Q: 2, J: 1 }

/** The high-card points in `cards`: ace 4, king 3, queen 2, jack 1. */
export function hcpOf(cards: Iterable<string>): number {
  let n = 0
  for (const c of cards) n += HCP[c[1]] ?? 0
  return n
}

/** The facts of thirteen cards. */
export function handOf(cards: readonly string[]): Hand {
  const zero = (): Record<Suit, number> => ({ C: 0, D: 0, H: 0, S: 0 })
  const hand: Hand = { hcp: hcpOf(cards), length: zero(), aces: 0, kings: 0, top: zero(), ak: zero() }
  for (const c of cards) {
    const s = c[0] as Suit
    const r = c[1]
    if (!(s in hand.length) || !'23456789TJQKA'.includes(r) || c.length !== 2) {
      throw new RangeError(`not a card: ${JSON.stringify(c)}`)
    }
    hand.length[s]++
    if (r === 'A') hand.aces++
    if (r === 'K') hand.kings++
    if (r === 'A' || r === 'K' || r === 'Q') hand.top[s]++
    if (r === 'A' || r === 'K') hand.ak[s]++
  }
  return hand
}

function lengths(hand: Hand): number[] {
  return SUITS.map((s) => hand.length[s])
}

/** Cards in the shortest suit. */
export function shortest(hand: Hand): number {
  return Math.min(...lengths(hand))
}

/** How many suits are exactly two long. */
export function doubletons(hand: Hand): number {
  return lengths(hand).filter((n) => n === 2).length
}

/** A point for each card past four in a suit. */
export function lengthPoints(hand: Hand): number {
  return lengths(hand).reduce((pts, n) => pts + Math.max(n - 4, 0), 0)
}

/** HCP plus length points. */
export function totalPoints(hand: Hand): number {
  return hand.hcp + lengthPoints(hand)
}

/**
 * Dummy points for shortness outside `trump`: with four or more trumps a void
 * 5, a singleton 3, a doubleton 1; with three, 3/2/1; with two or fewer,
 * nothing.
 */
export function shortSuitPoints(hand: Hand, trump: Suit): number {
  const trumps = hand.length[trump]
  if (trumps <= 2) return 0
  const scale = trumps >= 4 ? [5, 3, 1] : [3, 2, 1]
  return lengths(hand).reduce((pts, n) => pts + (n <= 2 ? scale[n] : 0), 0)
}

/** HCP plus short-suit points for `trump`. */
export function supportPoints(hand: Hand, trump: Suit): number {
  return hand.hcp + shortSuitPoints(hand, trump)
}

/** HCP plus the lengths of the two longest suits. */
export function ruleOf20(hand: Hand): number {
  const [a, b] = lengths(hand).sort((x, y) => y - x)
  return hand.hcp + a + b
}

/** The HCP of the queens and jacks. */
export function queensJacks(hand: Hand): number {
  return hand.hcp - HCP.A * hand.aces - HCP.K * hand.kings
}

/** Aces and kings outside `trump`. */
export function sideAk(hand: Hand, trump: Suit): number {
  return SUITS.reduce((n, s) => n + (s === trump ? 0 : hand.ak[s]), 0)
}

// --- when ----------------------------------------------------------------------

/** A range: at least `min`, at most `max`; a bound left out is open. */
export type Limits = { min?: number; max?: number }
export type TrumpLimits = Limits & { trump: Suit }

/**
 * The hands a call needs, as bidc writes it (bridgetypes/when.py). Every key
 * present must hold: the top-level bounds, one case of `anyOf`, and each group
 * of `allOf`. `notes` are never evaluated; `{}` holds for every hand.
 */
export type When = {
  hcp?: Limits
  /** HCP plus a point for each card past four in a suit. */
  totalPoints?: Limits
  /** HCP plus shortness points, as dummy for `trump`. */
  supportPoints?: TrumpLimits
  /** HCP plus the lengths of the two longest suits. */
  ruleOf20?: Limits
  /** Cards held, by suit. */
  length?: Partial<Record<Suit, Limits>>
  /** Cards in the shortest suit. */
  shortness?: Limits
  /** How many suits are exactly two long. */
  doubletons?: Limits
  aces?: Limits
  kings?: Limits
  /** The HCP of the queens and jacks. */
  qj?: Limits
  /** How many of the ace, king and queen, by suit. */
  top?: Partial<Record<Suit, Limits>>
  /** How many of the ace and king, by suit. */
  ak?: Partial<Record<Suit, Limits>>
  /** Aces and kings outside `trump`. */
  sideAk?: TrumpLimits
  /** Suit `longer` has more cards than `shorter`, or as many when `orEqual`. */
  longer?: { longer: Suit; shorter: Suit; orEqual?: boolean }[]
  notes?: string[]
  anyOf?: When[]
  allOf?: When[]
}

function within(n: number, r: Limits | undefined): boolean {
  return !r || ((r.min == null || n >= r.min) && (r.max == null || n <= r.max))
}

function withinBySuit(counts: Record<Suit, number>, by: Partial<Record<Suit, Limits>> | undefined): boolean {
  return !by || SUITS.every((s) => within(counts[s], by[s]))
}

/** Does `hand` meet `when`? */
export function matches(hand: Hand, when: When): boolean {
  return (
    within(hand.hcp, when.hcp) &&
    within(totalPoints(hand), when.totalPoints) &&
    (!when.supportPoints || within(supportPoints(hand, when.supportPoints.trump), when.supportPoints)) &&
    within(ruleOf20(hand), when.ruleOf20) &&
    withinBySuit(hand.length, when.length) &&
    within(shortest(hand), when.shortness) &&
    within(doubletons(hand), when.doubletons) &&
    within(hand.aces, when.aces) &&
    within(hand.kings, when.kings) &&
    within(queensJacks(hand), when.qj) &&
    withinBySuit(hand.top, when.top) &&
    withinBySuit(hand.ak, when.ak) &&
    (!when.sideAk || within(sideAk(hand, when.sideAk.trump), when.sideAk)) &&
    (when.longer ?? []).every((l) =>
      l.orEqual ? hand.length[l.longer] >= hand.length[l.shorter] : hand.length[l.longer] > hand.length[l.shorter],
    ) &&
    (!when.anyOf || when.anyOf.some((w) => matches(hand, w))) &&
    (when.allOf ?? []).every((w) => matches(hand, w))
  )
}
