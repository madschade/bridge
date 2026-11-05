"""`bidc editor install|uninstall`: `.bid` syntax highlighting in a VS Code-family editor."""

from __future__ import annotations

import json
import shutil
from pathlib import Path

from bidc.core.lang.errors import SourceError

from .common import ROOT

#: The syntax-highlighting extension for `.bid` files.
EDITOR_EXT = ROOT / "editors" / "vscode"

#: Where each VS Code-family editor loads unpacked extensions from. The same
#: relative path under the home directory on macOS, Linux and Windows.
EDITOR_DIRS = {
    "vscode": Path(".vscode") / "extensions",
    "insiders": Path(".vscode-insiders") / "extensions",
    "cursor": Path(".cursor") / "extensions",
    "vscodium": Path(".vscode-oss") / "extensions",
}


def _extension_target(args) -> Path:
    """`<extensions dir>/<publisher>.<name>-<version>`, the folder name VS Code expects."""

    meta = json.loads((EDITOR_EXT / "package.json").read_text(encoding="utf-8"))
    base = args.extensions_dir or Path.home() / EDITOR_DIRS[args.editor]
    return base / f"{meta['publisher']}.{meta['name']}-{meta['version']}"


def _is_ours(path: Path) -> bool:
    """A link to this checkout, or a copy of it. Anything else is left alone."""
    if path.is_symlink():
        return path.resolve() == EDITOR_EXT.resolve()
    return path.is_dir() and (path / "syntaxes" / "bid.tmLanguage.json").exists()


def cmd_editor_install(args) -> int:
    """Install `.bid` highlighting into a VS Code-family editor.

    Symlinks by default, so grammar edits in `editors/vscode/` show up on the
    next window reload. `--copy` installs a snapshot instead, for when the
    checkout may move or symlinks are unavailable (Windows without developer
    mode).
    """

    target = _extension_target(args)
    if not target.parent.exists():
        raise SourceError(
            None,
            f"{target.parent} does not exist",
            f"is {args.editor} installed? pass --editor or --extensions-dir",
        )
    if target.exists() or target.is_symlink():
        if not _is_ours(target):
            raise SourceError(None, f"{target} exists and is not this extension; leaving it")
        if target.is_symlink():
            target.unlink()
        else:
            shutil.rmtree(target)

    if args.copy:
        shutil.copytree(EDITOR_EXT, target)
        how = "copied"
    else:
        target.symlink_to(EDITOR_EXT, target_is_directory=True)
        how = "linked"
    print(f"{how} {target}\n  -> {EDITOR_EXT}")
    print("reload the editor window (Developer: Reload Window) to pick it up")
    return 0


def cmd_editor_uninstall(args) -> int:

    target = _extension_target(args)
    if not (target.exists() or target.is_symlink()):
        print(f"not installed: {target}")
        return 0
    if not _is_ours(target):
        raise SourceError(None, f"{target} is not this extension; leaving it")
    if target.is_symlink():
        target.unlink()
    else:
        shutil.rmtree(target)
    print(f"removed {target}")
    return 0
