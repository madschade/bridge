"""`import` and `replace`: one system built from shared modules, overriding
what it plays differently."""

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


def _calls(rs: RuleSet) -> list[CallRule]:
    return [r for r in rs.rules if isinstance(r, CallRule)]
