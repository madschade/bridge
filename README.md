# bridge

| directory | what it is |
|---|---|
| [`types/`](./types) | `bridgetypes`: the vocabulary of bridge as types (suits, strains, ranks, cards, seats, calls, auctions, contracts, deals, boards, vulnerability), shared by every package |
| [`bid/`](./bid) | the `.bid` bidding-system language, the `bidc` compiler (in Lean), SAYC and 2/1 Game Force written in it, and `bidreader`, which bids a hand from an export |
| [`play/`](./play) | the `.play` card-play strategy language, the `playc` compiler, the table, and the Python runtime |
| [`sim/`](./sim) | `bridgesim`: bots bidding and playing deals against each other, scored at duplicate |
| [`score/`](./score) | `score`: duplicate scoring, IMPs, and expected scores over a spread of tricks |
| [`model/`](./model) | `model`: bidding models trained and measured on the deal corpus |
| [`data/`](./data) | `deals`: the deal corpus, deals with their double-dummy tables and par scores |

## Python

One environment for the whole repo: `pyproject.toml` at the top is a
[uv workspace](https://docs.astral.sh/uv/concepts/projects/workspaces/), each
Python package above is a member (`bid/reader`, not the compiler, in `bid/`),
and there is a single `.venv` and `uv.lock`
here. pytest, ruff, ast-grep and pyright are pinned dev dependencies, so
`uv run ruff` is the same version everywhere.

`ruff.toml`, `pyrightconfig.json` and `sgconfig.yml` extend the base configs in
the [dotfiles](https://github.com/madschade/dotfiles) repo, and the Justfile
imports its `lint` and `fmt`; dotfiles must be checked out next to this one
(`../dotfiles`).

```sh
just sync           # create / update .venv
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
