"""Reading a system's sources: its `.bid` files and every module they import."""

from __future__ import annotations

from pathlib import Path

from .decl import parse_program
from .errors import SourceError
from .lines import Node, read_file
from .program import Program


def discover_systems(src: Path) -> list[Path]:
    """Every `systems/<id>/` holding at least one `.bid` file.

    A single directory of `.bid` files is also accepted, so `--src` can point
    straight at one system.
    """
    if not src.exists():
        raise SourceError(None, f"no source directory at {src}")
    if any(src.glob("*.bid")):
        return [src]
    found = sorted(d for d in src.iterdir() if d.is_dir() and any(d.glob("*.bid")))
    if not found:
        raise SourceError(
            None,
            f"no .bid files under {src}",
            "expected systems/<id>/*.bid",
        )
    return found


def read_sources(src_dir: Path) -> tuple[Program, list[Path]]:
    files = sorted(src_dir.rglob("*.bid"))
    if not files:
        raise SourceError(None, f"no .bid files under {src_dir}")
    forests = [read_file(f, src_dir) for f in files]
    modules = _read_imports(forests, src_dir)
    files += [path for path, _ in modules]
    program = parse_program(forests + [forest for _, forest in modules])
    # The directory name is the system's identity — `out/<id>/` is keyed off
    # it — so a mismatch is a mistake worth catching.
    if program.system_id != src_dir.name:
        raise SourceError(
            None,
            f"{src_dir}/ declares `system {program.system_id}` but sits in a "
            f"directory named {src_dir.name!r}",
            "rename the directory, or change the `system` declaration to match",
        )
    return program, files


def _conventions_dir(src_dir: Path) -> Path | None:
    """The nearest `conventions/` directory above a system: `bid/conventions/`
    for `bid/systems/<id>/`."""
    for parent in src_dir.resolve().parents:
        if (parent / "conventions").is_dir():
            return parent / "conventions"
    return None


def _read_imports(forests: list[list[Node]], src_dir: Path) -> list[tuple[Path, list[Node]]]:
    """Every module the system imports, directly or through another module,
    each read once. `import stayman` reads `conventions/stayman.bid`."""
    found: dict[str, tuple[Path, list[Node]]] = {}
    root = _conventions_dir(src_dir)

    def visit(forest: list[Node], chain: tuple[str, ...]) -> None:
        for node in forest:
            if node.head != "import":
                continue
            for name in (n.strip() for n in node.rest.split(",")):
                if not name:
                    raise node.error("`import` needs a module name", "e.g. import stayman")
                if name in chain:
                    cycle = " -> ".join((*chain[chain.index(name) :], name))
                    raise node.error(f"import cycle: {cycle}")
                if name in found:
                    continue
                path = root / f"{name}.bid" if root else None
                if root is None or path is None or not path.is_file():
                    have = sorted(p.stem for p in root.glob("*.bid")) if root else []
                    raise node.error(
                        f"no module named {name!r}",
                        f"modules are conventions/<name>.bid; have: {', '.join(have) or 'none'}",
                    )
                module = read_file(path, root.parent)
                for decl in module:
                    if decl.head == "system":
                        raise decl.error(
                            "a module cannot declare a system",
                            "the importing system's own files carry `system`",
                        )
                found[name] = (path, module)
                visit(module, (*chain, name))

    for forest in forests:
        visit(forest, ())
    return list(found.values())
