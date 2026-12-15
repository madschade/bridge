// Every bidding system bidc compiled, by id. Generated: not to be edited.

import type { SystemEntry } from './bidder.ts'

export const systems: SystemEntry[] = [
  {
    id: "two",
    title: "Mini",
    summary: "A test fixture.",
    load: () => import('./two.ts').then((m) => new m.Two()),
  },
  {
    id: "one",
    title: "Mini",
    summary: "A test fixture.",
    load: () => import('./one.ts').then((m) => new m.One()),
  },
]
