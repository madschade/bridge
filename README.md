# bridge

Tools for the card game bridge: mostly formalizing bidding systems, with some
work on card play and simulation.

This is a personal project; expect changes and refactors and incomplete or messy code :)

## Bidding

A bidding system is written in `.bid`, a small language of rules: each call,
the hands that make it, and what it tells partner. `bidc`, a compiler written
in Lean 4, walks every auction a system bids, checking as it goes that each
situation marked `cover` gives every hand a call and that no hand has two
calls at the highest priority, and compiles the system to a Python and a
TypeScript module. The meaning of a system is defined in Lean, and the checks
and the decision table are proved against it; the Python and TypeScript
modules are tested against the compiler, not proved. Its
[documentation](https://madschade.github.io/bridge/bidc/) shows what is proved
where. SAYC, 2/1 Game Force and Goren are written in it.

```
# Facing partner's one-of-a-major opening
3{M}       {M} 3+, sp 10-11   priority 2
  shows three+ {M:name}; 10-11 support points
  why   The limit raise: invitational, not forcing. Opener passes with a
        minimum and bids game with anything extra.
  agree {M}
  forcing invitational
```

A hand no call covers is a compile error, with example hands. Here no opening takes a hand of 22 HCP or more:

<!-- output of tests/golden/fast/check/readme -->
```
openings.bid:3: error: `cover` fails in root '__root__': 19352 of 93692 reachable hand classes match no call here
   hint: uncovered examples: 9-3-1-0 22hcp 2A 3K, 9-3-1-0 22hcp 3A 2K, 9-3-1-0 23hcp 3A 2K
         add a branch for them, or widen a range
```

A compiled system is a class you import:

```python
from systems.index import SYSTEMS  # bidc emit --python-out systems

sayc = SYSTEMS[0].load()
sayc.bid(auction, hand)  # the call SAYC makes, or None
sayc.calls(auction)  # every call it makes there, with what each means
```

## Play and simulation

Card play has its own language, `.play` (a work in progress), with strategies
from random to look-ahead. A simulator sets systems and strategies against each
other at duplicate, and bidding models are trained against them on a corpus of
deals solved double dummy.

## Bridgle

[bridgle](https://bridgle.madschade.com) bids and plays with the systems,
strategies and runtimes built here.

## Structure

| directory | what it is |
|---|---|
| [`bid/`](./bid) | the `.bid` language, the `bidc` compiler (Lean), the [systems](./bid/systems) written in it, and [`bidreader`](./bid/reader), the `System` class compiled systems extend |
| [`play/`](./play) | the `.play` card-play strategy language, the `playc` compiler, the table, and the Python runtime |
| [`sim/`](./sim) | `bridgesim`: bots bidding and playing deals against each other, scored at duplicate |
| [`score/`](./score) | `score`: duplicate scoring, IMPs, and expected scores over a spread of tricks |
| [`model/`](./model) | `model`: bidding models trained and measured on the deal corpus |
| [`data/`](./data) | `deals`: the deal corpus, deals with their double-dummy tables and par scores |
| [`types/`](./types) | `bridgetypes`: suits, cards, seats, calls, auctions, contracts, deals and boards as types, shared by every Python package |

## Setup

Install [Homebrew](https://brew.sh) (macOS or Linux), then:

```sh
brew install just
git clone https://github.com/madschade/bridge
cd bridge
just setup
```

`just setup` installs uv, Lean (through elan), Node and Bazelisk, builds
`bidc` and puts it and `playc` on your PATH, creates `.venv`, and builds the
systems and strategies the simulator reads. `just setup vscode` (or `cursor`)
also installs `.bid` and `.play` highlighting. It is safe to run again.

`sim` and `data` use [DDS](https://github.com/dds-bridge/dds), the double-dummy
solver, through its Python package `dds3`, which is not on PyPI. `just setup`
clones DDS to `../../dds-bridge/dds` from this repo, where uv looks for the
wheel, and builds it there; the first build downloads DDS's toolchain.

Then:

```sh
uv run pytest -q                                   # every Python package's tests
just bid test                                      # the compiler's golden tests
bidc explain 1H-P --system sayc                    # what SAYC says after 1H Pass
just sim batch sayc/basic two-over-one/basic 10    # ten deals, bid, played and scored
```

## Python

One environment for the whole repo: `pyproject.toml` at the top is a
[uv workspace](https://docs.astral.sh/uv/concepts/projects/workspaces/), each
Python package above is a member (`bid/reader`, not the compiler, in `bid/`),
and there is a single `.venv` and `uv.lock`
here. pytest, ruff, ast-grep and pyright are pinned dev dependencies, so
`uv run ruff` is the same version everywhere.

`ruff.toml`, `pyrightconfig.json` and `sgconfig.yml` extend the shared configs
in `.lint/`, and the Justfile imports `lint` and `fmt` from there.

```sh
just sync           # update .venv after a change to uv.lock or a pyproject.toml
just lint           # ruff, ast-grep and pyright type checks, every package
just fmt            # apply ruff fixes and formatting
just install        # `bidc` and `playc` on your PATH + .bid and .play highlighting in VS Code
just install bid    # only one of them: `bid` or `play`
just install all cursor   # highlighting in cursor / insiders / vscodium instead; `no` to skip it
just uninstall      # takes the same arguments
just bid check      # any recipe in bid/Justfile, run from the repo root
just play check     # any recipe in play/Justfile, likewise
just sim prepare    # any recipe in sim/Justfile, likewise
just score test     # any recipe in score/Justfile, likewise
just model test     # any recipe in model/Justfile, likewise
```

A new package is a directory with its own `pyproject.toml`, added to
`[tool.uv.workspace].members`.

## How it is made

Code written with AI, mostly [Claude Code](https://claude.com/claude-code). I designed the
languages, the systems, and directed and reviewed the
implementation.
