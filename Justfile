# Bidding-system language and compiler: `just bid <recipe>`, e.g. `just bid install`
mod bid

# List every recipe, including each module's
default:
    @just --list --list-submodules

# Create or update the repo-wide .venv from uv.lock (every package, plus pytest and ruff)
sync:
    uv sync

# Lint and format-check every package (config: ruff.toml, extending ../dotfiles/ruff.toml)
lint:
    uv run ruff check .
    uv run ruff format --check .

# Apply ruff's fixes and formatting
fmt:
    uv run ruff check --fix .
    uv run ruff format .
