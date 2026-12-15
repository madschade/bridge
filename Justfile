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

# `lint` and `fmt`: ruff, ast-grep and pyright, configured in .lint/
import '.lint/python.just'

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

# Set up a fresh clone, with Homebrew: uv, Lean, Node and Bazelisk; DDS beside the repo and its dds3 wheel; .venv; `bidc` and `playc` on your PATH; the simulator's systems and strategies. `just setup vscode` (or cursor, …) adds highlighting. Safe to run again
setup editor="no":
    #!/usr/bin/env bash
    set -euo pipefail
    brew install uv bazelisk node
    just bid tools
    dds={{quote(justfile_directory() / ".." / ".." / "dds-bridge" / "dds")}}
    if [ ! -d "$dds" ]; then git clone https://github.com/dds-bridge/dds "$dds"; fi
    just sim dds
    just install all {{editor}}
    just sim prepare

# Create or update the repo-wide .venv from uv.lock (every package, plus pytest and ruff)
sync:
    uv sync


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
    for p in types bid/reader play sim score model data; do
        (cd "$root/$p" && uv run pytest -q -m "$marker" --cov --cov-config="$root/pyproject.toml" --cov-append --cov-report=)
    done
    uv run coverage report --rcfile="$root/pyproject.toml"
    uv run coverage html --rcfile="$root/pyproject.toml"
