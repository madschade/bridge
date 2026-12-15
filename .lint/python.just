# Lint, format-check and type-check: ruff, ast-grep and pyright, each extending its base config
lint:
    uv run ruff check .
    uv run ruff format --check .
    uv run ast-grep scan
    uv run pyright

# Apply ruff's fixes and formatting
fmt:
    uv run ruff check --fix .
    uv run ruff format .
