# bridge

| directory | what it is |
|---|---|
| [`bid/`](./bid) | the `.bid` bidding-system language, the `bidc` compiler, and SAYC written in it |

## Python

One environment for the whole repo: `pyproject.toml` at the top is a
[uv workspace](https://docs.astral.sh/uv/concepts/projects/workspaces/), each
directory above is a member package, and there is a single `.venv` and `uv.lock`
here. pytest and ruff are pinned dev dependencies, so `uv run ruff` is the same
version everywhere.

`ruff.toml` extends the base config in the
[dotfiles](https://github.com/madschade/dotfiles) repo, which must be checked
out next to this one (`../dotfiles`).

```sh
just sync           # create / update .venv
just lint           # ruff check + format check, every package
just fmt            # apply ruff fixes and formatting
just bid install    # put `bidc` on your PATH + .bid highlighting in VS Code (`just bid install no` to skip)
just bid check      # any recipe in bid/Justfile, run from the repo root
```

A new package is a directory with its own `pyproject.toml`, added to
`[tool.uv.workspace].members`.
