# Systems

One folder per bidding system, named by its id. Every `.bid` file in a folder
is read together as one system. The numbers in the file names order the
chapters for a reader. Each system's `conformance/` holds its specification as
cases (see [Conformance](../README.md#conformance)).

| id | system | extends | source |
|---|---|---|---|
| [`sayc-booklet`](sayc-booklet) | Standard American Yellow Card, as the booklet states it | | the ACBL's SAYC booklet |
| [`sayc`](sayc) | Standard American Yellow Card, with a call for every hand | `sayc-booklet` | the booklet, and common practice where it is silent |
| [`two-over-one`](two-over-one) | 2/1 Game Force | `sayc` | |
| [`goren`](goren) | Enderton's Simple Goren | | [Bert Enderton's bidding sheet](https://www.cs.cmu.edu/~hde/bidding.htm) |

## `sayc-booklet`

What the booklet says, and no more. Where the booklet allows two calls for one
hand, one is ranked first and its comment says so. Values its words leave
open are named `const`s in `02-tuning.bid`, and the common game and slam
figures in `01-point-counts.bid`.

| file | holds |
|---|---|
| `10-standard-openings.bid` | the openings |
| `11-preempts.bid` | weak twos, and three- and four-level preempts |
| `20-major-responses.bid`, `21-minor-responses.bid` | responses to one of a suit, with Jacoby 2NT |
| `30-notrump.bid` | Stayman, Jacoby transfers, and their continuations |
| `40-strong-2c.bid` | the strong artificial 2♣, to the end of its auction |
| `41-weak-two-responses.bid`, `42-preempt-responses.bid` | facing a weak two or a three-level preempt |
| `50-opener-rebid.bid`, `51-responder-rebid.bid` | the second round |
| `60-overcalls.bid`, `61-advancing.bid` | coming in over their opening, and partner's answer |
| `62-competing-over-our-opening.bid`, `63-sos-redoubles.bid` | when they come in over ours |
| `70-slam.bid` | Blackwood, Gerber and the Grand Slam Force |

## `sayc`

`sayc-booklet` with a call for every hand.

| file | holds |
|---|---|
| `10-booklet-departures.bid` | where it plays differently from the booklet |
| `20-where-the-booklet-is-silent.bid` | what it adds where the booklet says nothing |
| `30-placing-the-contract.bid` | game, invite or stop, at any seat |
| `31-competing-no-fit.bid` | competing once neither side has a fit |
| `32-doubled-contracts.bid` | standing or running when our contract is doubled |

## `two-over-one`

`sayc` with a game-forcing two-over-one response, a semi-forcing 1NT response
to a major, and weak jump shifts. Its conformance includes `sayc`'s cases,
except the ones it plays differently.

## `goren`

Classic Goren from a one-page sheet: five-card majors, a 16-18 1NT, strong
forcing two-bids with a 2NT negative, forcing jump raises, Stayman, Blackwood
and Gerber. Where the sheet says nothing, the files use the plainest natural
agreement, in a comment beginning "Not on the sheet".

## A new system

A folder with a `00-system.bid` that declares it:

```
system my-system
  name My System
  summary One line on what it plays.
  extends sayc
```

With `extends`, the folder holds only what it plays differently. See
[Extending a system](../README.md#extending-a-system).
