# The vocabulary of bridge as types, shared by every package: `just types <recipe>`, e.g. `just types test`
mod types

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

# The deal corpus, data/deals.db: `just data <recipe>`, e.g. `just data build 100000`
mod data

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

# Test coverage of every package, combined into one report (and out/coverage/); `integration=yes` adds bid's real-system tests (minutes)
cov integration="no":
    #!/usr/bin/env bash
    set -euo pipefail
    case "{{integration}}" in yes|no) ;; *) echo "integration is yes or no" >&2; exit 1 ;; esac
    root="{{justfile_directory()}}"
    export COVERAGE_FILE="$root/.coverage"
    rm -f "$COVERAGE_FILE"
    marker="not integration"
    if [ "{{integration}}" = yes ]; then marker=""; fi
    for p in types bid play sim score model data; do
        (cd "$root/$p" && uv run pytest -q -m "$marker" --cov --cov-config="$root/pyproject.toml" --cov-append --cov-report=)
    done
    uv run coverage report --rcfile="$root/pyproject.toml"
    uv run coverage html --rcfile="$root/pyproject.toml"
