"""Installing `.play` syntax highlighting into a VS Code-family editor.

The extension lives in `editors/vscode/`. It is symlinked into the editor's
extensions directory by default, so grammar edits show up on the next window
reload; `--copy` installs a snapshot instead, for when the checkout may move or
symlinks are unavailable (Windows without developer mode).
"""

from __future__ import annotations

import json
import shutil
from pathlib import Path

from playc.core.lines import SourceError

EXTENSION = Path(__file__).resolve().parents[3] / "editors" / "vscode"
GRAMMAR = EXTENSION / "syntaxes" / "play.tmLanguage.json"

#: Where each editor loads unpacked extensions from. The same relative path
#: under the home directory on macOS, Linux and Windows.
EDITOR_DIRS = {
    "vscode": Path(".vscode") / "extensions",
    "insiders": Path(".vscode-insiders") / "extensions",
    "cursor": Path(".cursor") / "extensions",
    "vscodium": Path(".vscode-oss") / "extensions",
}


def target(editor: str, extensions_dir: Path | None = None) -> Path:
    """`<extensions dir>/<publisher>.<name>-<version>`, the folder name VS Code expects."""
    meta = json.loads((EXTENSION / "package.json").read_text(encoding="utf-8"))
    base = extensions_dir or Path.home() / EDITOR_DIRS[editor]
    return base / f"{meta['publisher']}.{meta['name']}-{meta['version']}"


def _is_ours(path: Path) -> bool:
    """A link to this checkout, or a copy of it. Anything else is left alone."""
    if path.is_symlink():
        return path.resolve() == EXTENSION.resolve()
    return path.is_dir() and (path / "syntaxes" / GRAMMAR.name).exists()


def _remove(path: Path) -> None:
    if path.is_symlink():
        path.unlink()
    else:
        shutil.rmtree(path)


def install(editor: str, extensions_dir: Path | None = None, *, copy: bool = False) -> str:
    dest = target(editor, extensions_dir)
    if not dest.parent.exists():
        raise SourceError(
            None,
            f"{dest.parent} does not exist",
            f"is {editor} installed? pass --editor or --extensions-dir",
        )
    if dest.exists() or dest.is_symlink():
        if not _is_ours(dest):
            raise SourceError(None, f"{dest} exists and is not this extension; leaving it")
        _remove(dest)
    if copy:
        shutil.copytree(EXTENSION, dest)
    else:
        dest.symlink_to(EXTENSION, target_is_directory=True)
    how = "copied" if copy else "linked"
    return (
        f"{how} {dest}\n  -> {EXTENSION}\n"
        "reload the editor window (Developer: Reload Window) to pick it up"
    )


def uninstall(editor: str, extensions_dir: Path | None = None) -> str:
    dest = target(editor, extensions_dir)
    if not (dest.exists() or dest.is_symlink()):
        return f"not installed: {dest}"
    if not _is_ours(dest):
        raise SourceError(None, f"{dest} is not this extension; leaving it")
    _remove(dest)
    return f"removed {dest}"


def cmd_editor_install(args) -> int:
    print(install(args.editor, args.extensions_dir, copy=args.copy))
    return 0


def cmd_editor_uninstall(args) -> int:
    print(uninstall(args.editor, args.extensions_dir))
    return 0
