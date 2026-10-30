# Bidding-system language and compiler: `just bid <recipe>`, e.g. `just bid install`
mod bid

# Card-play strategies, compiler and runtime: `just play <recipe>`, e.g. `just play check`
mod play

# Bots bidding and playing against each other: `just sim <recipe>`, e.g. `just sim compare sayc/basic two-over-one/basic`
mod sim

# Duplicate scoring: `just score <recipe>`, e.g. `just score test`
mod score

# Bidding models on the deal corpus: `just model <recipe>`, e.g. `just model measure sayc`
mod model

# List every recipe, including each module's
default:
    @just --list --list-submodules

# Install `bidc` and `playc` on your PATH with editor highlighting; `which=bid` or `which=play` for one, `editor=no` to skip highlighting
install which="all" editor="vscode":
    #!/usr/bin/env bash
    set -euo pipefail
    case "{{which}}" in all|bid|play) ;; *) echo "which is all, bid or play" >&2; exit 1 ;; esac
    if [ "{{which}}" != play ]; then just bid install {{editor}}; fi
    if [ "{{which}}" != bid ]; then just play install {{editor}}; fi

# Remove what `install` added; takes the same arguments
uninstall which="all" editor="vscode":
    #!/usr/bin/env bash
    set -euo pipefail
    case "{{which}}" in all|bid|play) ;; *) echo "which is all, bid or play" >&2; exit 1 ;; esac
    if [ "{{which}}" != play ]; then just bid uninstall {{editor}}; fi
    if [ "{{which}}" != bid ]; then just play uninstall {{editor}}; fi

# Create or update the repo-wide .venv from uv.lock (every package, plus pytest and ruff)
sync:
    uv sync

# Lint and format-check every package (config: ruff.toml, extending ../dotfiles/ruff.toml)
lint:
    uv run ruff check .
    uv run ruff format --check .
    uv run ast-grep scan

# Apply ruff's fixes and formatting
fmt:
    uv run ruff check --fix .
    uv run ruff format .
