# --- install -----------------------------------------------------------------

# Install `bidc` on your PATH (editable: it reads systems/ from this checkout, so .bid edits apply without reinstalling)
install:
    uv tool install --editable --force .
    @echo "installed: $(command -v bidc)"

# Remove `bidc` from your PATH
uninstall:
    uv tool uninstall bidc

# Install .bid syntax highlighting, e.g. `just editor-install cursor` (then reload the window)
editor-install editor="vscode":
    uv run bidc editor install --editor {{editor}}

# Remove .bid syntax highlighting from the editor
editor-uninstall editor="vscode":
    uv run bidc editor uninstall --editor {{editor}}

# --- develop -----------------------------------------------------------------

# Compile every system and report; fails on any error
check:
    uv run bidc check

# Compile and write out/<system>/
build:
    uv run bidc build

# Show what the system says at one position, e.g. `just explain 1H-P-1S`
explain auction="":
    uv run bidc explain {{auction}}

# Size and shape of the compiled graph
stats:
    uv run bidc stats

# Run the compiler's test suite
test:
    uv run pytest -q

# Lint and format-check
lint:
    uv run ruff check .
    uv run ruff format --check .
