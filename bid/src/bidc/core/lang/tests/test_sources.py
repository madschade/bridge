"""`import`, `extends`, `replace` and `extend`: one system built from shared
modules or from another system, changing what it plays differently."""

from __future__ import annotations

from pathlib import Path

import pytest

from bidc.core.lang.call_rule import CallRule
from bidc.core.lang.decl import parse_program
from bidc.core.lang.errors import SourceError
from bidc.core.lang.lines import read_nodes
from bidc.core.lang.rule_set import RuleSet
from bidc.core.lang.sources import read_sources

OPENINGS = """\
def opening  hcp 12+

block openings
  cover
  1S    opening, S 5+   priority 1
    shows five+ spades
  pass  priority -1   else
    shows no opening

open
  use openings

on responder, partner-opened 1-major as M, uncontested
  cover
  pass  any
"""


def layout(tmp_path: Path, system: str, **modules: str) -> Path:
    """`conventions/<name>.bid` per module, and the system in `systems/demo/`."""
    (tmp_path / "conventions").mkdir()
    for name, text in modules.items():
        (tmp_path / "conventions" / f"{name}.bid").write_text(text)
    src = tmp_path / "systems" / "demo"
    src.mkdir(parents=True)
    (src / "00-system.bid").write_text(system)
    return src


def systems(tmp_path: Path, modules: dict[str, str], **systems: str) -> Path:
    """`conventions/<name>.bid` per module, and `systems/<id>/00-system.bid` per
    system; the `systems/` directory."""
    (tmp_path / "conventions").mkdir(exist_ok=True)
    for name, text in modules.items():
        (tmp_path / "conventions" / f"{name}.bid").write_text(text)
    for sid, text in systems.items():
        d = tmp_path / "systems" / sid
        d.mkdir(parents=True)
        (d / "00-system.bid").write_text(text)
    return tmp_path / "systems"


def parse(*texts: str):
    return parse_program([read_nodes(t, f"f{i}.bid") for i, t in enumerate(texts)])


# --- import ------------------------------------------------------------------


def test_import_reads_the_module(tmp_path):
    src = layout(tmp_path, "system demo\nimport openings\n", openings=OPENINGS)
    program, files = read_sources(src)
    assert "openings" in program.blocks and program.root is not None
    assert tmp_path / "conventions" / "openings.bid" in files
    assert str(program.blocks["openings"].loc) == "conventions/openings.bid:3"


def test_imports_are_transitive_and_read_once(tmp_path):
    src = layout(
        tmp_path,
        "system demo\nimport openings, raises\n",
        openings=OPENINGS,
        raises="import openings\n\nladder raise(M)\n  2{M}  {M} 3+\n",
    )
    program, files = read_sources(src)
    assert "raise" in program.blocks
    assert sum(f.name == "openings.bid" for f in files) == 1


def test_an_unknown_module_lists_the_ones_there(tmp_path):
    src = layout(tmp_path, "system demo\nimport opennings\n", openings=OPENINGS)
    with pytest.raises(SourceError, match="no module named 'opennings'") as excinfo:
        read_sources(src)
    assert "openings" in excinfo.value.hint


def test_an_import_cycle_is_an_error(tmp_path):
    src = layout(tmp_path, "system demo\nimport a\n", a="import b\n", b="import a\n")
    with pytest.raises(SourceError, match="import cycle: a -> b -> a"):
        read_sources(src)


def test_a_module_cannot_declare_a_system(tmp_path):
    src = layout(tmp_path, "system demo\nimport a\n", a="system other\n")
    with pytest.raises(SourceError, match="cannot declare a system"):
        read_sources(src)


def test_a_name_declared_twice_points_at_replace():
    with pytest.raises(SourceError, match=r"already declared at f0\.bid:3") as excinfo:
        parse(OPENINGS, "block openings\n  pass  any\n")
    assert "replace block openings" in excinfo.value.hint


def test_a_situation_described_twice_points_at_replace():
    with pytest.raises(SourceError, match=r"already described at f0\.bid:13") as excinfo:
        parse(OPENINGS, "on responder,partner-opened 1-major as M,  uncontested\n  pass  any\n")
    assert "replace on" in excinfo.value.hint


# --- replace -----------------------------------------------------------------


def test_replace_swaps_each_kind_of_declaration():
    program = parse(
        OPENINGS,
        """\
replace def opening  hcp 11+
replace block openings
  1S  opening, S 6+
replace on responder, partner-opened 1-major as M,uncontested
  pass  hcp <=5
replace open
  2C  hcp 22+
""",
    )
    assert program.defs["opening"].body == "hcp 11+"
    assert _calls(program.blocks["openings"])[0].when == "opening, S 6+"
    assert len(program.situations) == 1
    assert [r.when for r in _calls(program.situations[0])] == ["hcp <=5"]
    assert program.root is not None
    assert [r.pattern for r in _calls(program.root)] == ["2C"]


def test_replace_applies_whichever_file_comes_first():
    """A system's files sort before nothing in particular: the replacement
    finds the declaration even when it is read first."""
    program = parse("replace def opening  hcp 11+\n", OPENINGS)
    assert program.defs["opening"].body == "hcp 11+"


@pytest.mark.parametrize(
    ("text", "message"),
    [
        ("replace def nothing  hcp 1+\n", "no def nothing to replace"),
        ("replace ladder openings\n  pass  any\n", "no ladder openings to replace"),
        ("replace on opener, uncontested\n  pass  any\n", "no on opener, uncontested"),
        ("replace system demo\n", "cannot replace 'system'"),
    ],
)
def test_replace_needs_something_to_replace(text, message):
    with pytest.raises(SourceError, match=message):
        parse(OPENINGS, text)


def test_replacing_twice_is_an_error():
    with pytest.raises(SourceError, match=r"already replaced at f1\.bid:1"):
        parse(OPENINGS, "replace def opening  hcp 11+\n", "replace def opening  hcp 10+\n")


def test_replace_and_extend_apply_after_every_declaration_in_any_file():
    program = parse(
        "extend on responder, partner-opened 1-major as M, uncontested\n  2{M}  {M} 3+\n",
        "replace on responder, partner-opened 1-major as M, uncontested\n  pass  hcp <=5\n",
        OPENINGS,
    )
    assert [r.pattern for r in _calls(program.situations[0])] == ["pass", "2{M}"]


# --- extends -----------------------------------------------------------------

BASE = "system base\n  name Base\n  max-depth 30\nimport openings\n"


def test_extends_reads_the_base_system_first(tmp_path):
    root = systems(
        tmp_path,
        {"openings": OPENINGS},
        base=BASE,
        demo="system demo\n  name Demo\n  extends base\n\nreplace def opening  hcp 11+\n",
    )
    program, files = read_sources(root / "demo")
    assert (program.system_id, program.system_name, program.max_depth) == ("demo", "Demo", 30)
    assert program.defs["opening"].body == "hcp 11+"
    assert program.root is not None and "openings" in program.blocks
    assert files == [
        root / "base" / "00-system.bid",
        tmp_path / "conventions" / "openings.bid",
        root / "demo" / "00-system.bid",
    ]


def test_the_base_systems_files_are_named_with_their_directory(tmp_path):
    root = systems(
        tmp_path,
        {"openings": OPENINGS},
        base=BASE + "def strong  hcp 16+\n",
        demo="system demo\n  extends base\ndef weak  hcp <=10\n",
    )
    program, _ = read_sources(root / "demo")
    assert str(program.defs["strong"].loc) == "base/00-system.bid:5"
    assert str(program.defs["weak"].loc) == "00-system.bid:3"


def test_a_module_the_base_imports_is_not_read_again(tmp_path):
    root = systems(
        tmp_path,
        {"openings": OPENINGS, "raises": "import openings\n\nladder raise(M)\n  2{M}  {M} 3+\n"},
        base=BASE,
        demo="system demo\n  extends base\nimport openings, raises\n",
    )
    program, files = read_sources(root / "demo")
    assert "raise" in program.blocks
    assert sum(f.name == "openings.bid" for f in files) == 1


def test_a_system_may_replace_what_its_base_replaced(tmp_path):
    root = systems(
        tmp_path,
        {"openings": OPENINGS},
        base=BASE + "replace def opening  hcp 11+\n",
        demo="system demo\n  extends base\nreplace def opening  hcp 10+\n",
    )
    program, _ = read_sources(root / "demo")
    assert program.defs["opening"].body == "hcp 10+"


def test_extends_chains(tmp_path):
    root = systems(
        tmp_path,
        {"openings": OPENINGS},
        base=BASE,
        mid="system mid\n  extends base\ndef mid  hcp 1+\n",
        demo="system demo\n  extends mid\ndef top  hcp 2+\n",
    )
    program, _ = read_sources(root / "demo")
    assert {"opening", "mid", "top"} <= set(program.defs)


def test_an_unknown_base_lists_the_systems_there(tmp_path):
    root = systems(
        tmp_path, {"openings": OPENINGS}, base=BASE, demo="system demo\n  extends bsae\n"
    )
    with pytest.raises(SourceError, match="no system named 'bsae'") as excinfo:
        read_sources(root / "demo")
    assert "base" in excinfo.value.hint


def test_an_extends_cycle_is_an_error(tmp_path):
    root = systems(tmp_path, {}, a="system a\n  extends b\n", b="system b\n  extends a\n")
    with pytest.raises(SourceError, match="extends cycle: a -> b -> a"):
        read_sources(root / "a")


def test_a_system_extends_one_system(tmp_path):
    root = systems(
        tmp_path, {"openings": OPENINGS}, base=BASE, demo="system demo\n  extends base mid\n"
    )
    with pytest.raises(SourceError, match="`extends` takes one system id"):
        read_sources(root / "demo")


# --- extend ------------------------------------------------------------------


def test_extend_adds_rules_and_cover_to_a_situation():
    program = parse(
        OPENINGS.replace("  cover\n  pass  any\n", "  pass  hcp <=5\n"),
        """\
extend on responder,partner-opened 1-major as M, uncontested
  cover
  fallback
  2{M}  {M} 3+   priority 1
  pass  priority -1   else
""",
    )
    situation = program.situations[0]
    assert [r.pattern for r in _calls(situation)] == ["pass", "2{M}", "pass"]
    assert (situation.cover, situation.fallback) == (True, True)
    assert _calls(situation)[-1].is_else


@pytest.mark.parametrize(
    ("text", "message"),
    [
        ("extend on opener, uncontested\n  pass  any\n", "no on opener, uncontested to extend"),
        ("extend block openings\n  pass  any\n", "cannot extend 'block'"),
        (
            "extend on responder, partner-opened 1-major as M, uncontested\n  trump {M}\n",
            "`extend` adds rules, `cover` and `fallback`",
        ),
    ],
)
def test_extend_needs_a_situation_to_extend(text, message):
    with pytest.raises(SourceError, match=message):
        parse(OPENINGS, text)


def _calls(rs: RuleSet) -> list[CallRule]:
    return [r for r in rs.rules if isinstance(r, CallRule)]
