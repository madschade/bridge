"""Reading a system's sources: its `.bid` files, every module they import, and
the system it extends."""

from __future__ import annotations

from dataclasses import dataclass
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
    """A system's program, and every file it was read from.

    A system that `extends` another is that system's program with its own
    declarations read on top: `sayc` extending `sayc-booklet` reads
    `systems/sayc-booklet/`, its imports, then `systems/sayc/` and its imports.
    """
    layer = _read_layer(src_dir, src_dir, ())
    layer.program.fill_consts()
    return layer.program, layer.files


@dataclass(slots=True)
class _Layer:
    """A system read with everything it extends."""

    program: Program
    files: list[Path]
    #: Every module read so far, by name, so a system extending this one does
    #: not read one again.
    modules: set[str]


def _read_layer(src_dir: Path, name_root: Path, chain: tuple[str, ...]) -> _Layer:
    """One system on top of the one it extends. `name_root` is what source
    locations are written relative to: the system's own directory for the
    system being read, `systems/` for those it extends, so their files are
    told apart."""
    files = sorted(src_dir.rglob("*.bid"))
    if not files:
        raise SourceError(None, f"no .bid files under {src_dir}")
    forests = [read_file(f, name_root) for f in files]
    base = _read_base(forests, src_dir, (*chain, src_dir.name))
    modules = _read_imports(forests, src_dir, base.modules if base else set())
    program = parse_program(
        forests + [forest for _, _, forest in modules], base.program if base else None
    )
    # The directory name is the system's identity — `out/<id>/` is keyed off
    # it — so a mismatch is a mistake worth catching.
    if program.system_id != src_dir.name:
        raise SourceError(
            None,
            f"{src_dir}/ declares `system {program.system_id}` but sits in a "
            f"directory named {src_dir.name!r}",
            "rename the directory, or change the `system` declaration to match",
        )
    return _Layer(
        program,
        [*(base.files if base else []), *files, *(path for _, path, _ in modules)],
        {*(base.modules if base else set()), *(name for name, _, _ in modules)},
    )


def _read_base(forests: list[list[Node]], src_dir: Path, chain: tuple[str, ...]) -> _Layer | None:
    """The system this one `extends`, read from `systems/<id>/` beside it, or
    None."""
    extends = [
        field
        for forest in forests
        for decl in forest
        if decl.head == "system"
        for field in decl.children
        if field.head == "extends"
    ]
    if not extends:
        return None
    if len(extends) > 1:
        raise extends[1].error(f"the system already extends {extends[0].rest!r}")
    node = extends[0]
    parent = node.rest
    if not parent or " " in parent:
        raise node.error("`extends` takes one system id", "e.g. extends sayc-booklet")
    if parent in chain:
        cycle = " -> ".join((*chain[chain.index(parent) :], parent))
        raise node.error(f"extends cycle: {cycle}")
    parent_dir = src_dir.parent / parent
    if not parent_dir.is_dir() or not any(parent_dir.glob("*.bid")):
        have = sorted(
            d.name for d in src_dir.parent.iterdir() if d.is_dir() and any(d.glob("*.bid"))
        )
        raise node.error(
            f"no system named {parent!r}",
            f"systems are directories beside this one; have: {', '.join(have) or 'none'}",
        )
    return _read_layer(parent_dir, src_dir.parent, chain)


def _conventions_dir(src_dir: Path) -> Path | None:
    """The nearest `conventions/` directory above a system: `bid/conventions/`
    for `bid/systems/<id>/`."""
    for parent in src_dir.resolve().parents:
        if (parent / "conventions").is_dir():
            return parent / "conventions"
    return None


def _read_imports(
    forests: list[list[Node]], src_dir: Path, already: set[str]
) -> list[tuple[str, Path, list[Node]]]:
    """Every module the system imports, directly or through another module,
    each read once, less those in `already`: the ones the system it extends has
    read. `import stayman` reads `conventions/stayman.bid`."""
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
                if name in found or name in already:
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
    return [(name, path, module) for name, (path, module) in found.items()]
