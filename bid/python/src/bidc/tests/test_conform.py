"""The conformance runner: cases read from a `.conf` file and judged against the
small fixture system. The real systems' suites run as integration tests."""

from __future__ import annotations

from pathlib import Path

import pytest

from bidc.conform import Runner, load_cases, read_cases
from bidc.core.lang.errors import SourceError
from bidc.core.lang.sources import read_sources
from bidc.tests.support import MINI


@pytest.fixture(scope="module")
def runner() -> Runner:
    program, _ = read_sources(MINI)
    return Runner(program)


def _run(runner: Runner, tmp_path: Path, text: str):
    f = tmp_path / "case.conf"
    f.write_text(text)
    return [runner.run(c) for c in read_cases(f)]


def test_every_kind_of_expectation_passes_where_the_system_agrees(runner, tmp_path):
    [o] = _run(
        runner,
        tmp_path,
        """
case openings
  1N shows hcp 15-17, balanced
  1S shows S 5+
  2D absent
  hand 4-3-3-3 16 -> 1N
  auction 1S P
  trump S
  2S shows S 3+, sp 6-9
  2S not-forcing
  3S invitational
  hand 3-4-3-3 7 -> 2S
""",
    )
    assert o.passed, o.failures


def test_a_wrong_expectation_fails_with_a_reason(runner, tmp_path):
    [o] = _run(
        runner,
        tmp_path,
        """
case wrong
  1N shows hcp 16-17
  hand 4-3-3-3 16 -> 1S
  1S absent
  3N present
  auction 1S P
  2S forcing
""",
    )
    reasons = "\n".join(o.failures)
    assert "outside it, e.g." in reasons  # a witness hand for the stray range
    assert "the system bids 1N" in reasons
    assert "the system makes it" in reasons
    assert "does not make this call here" in reasons
    assert "leaves the force" in reasons
    assert len(o.failures) == 5


def test_an_auction_the_system_never_reaches_is_reported(runner, tmp_path):
    [o] = _run(runner, tmp_path, "case unreachable\n  auction 1H P\n  2H present\n")
    assert not o.passed
    assert "never reaches this auction" in o.failures[0]


def test_a_hand_no_call_takes_is_told_from_one_that_cannot_be_there(runner, tmp_path):
    system = tmp_path / "systems" / "gappy"
    system.mkdir(parents=True)
    (system / "00-system.bid").write_text("system gappy\nopen\n  1S  S 5+\n")
    program, _ = read_sources(system)
    [gap] = _run(Runner(program), tmp_path, "case gap\n  hand 4-3-3-3 10 -> 1S\n")
    assert gap.failures[0].endswith("no call here takes this hand")
    # Opener has shown five spades, so cannot hold a spade void.
    [shown] = _run(runner, tmp_path, "case shown\n  auction 1S P 2S P\n  hand 0-4-4-5 13 -> P\n")
    assert shown.failures[0].endswith("this hand cannot reach the position")


def test_a_compiler_error_at_a_checked_position_fails_the_case(tmp_path):
    system = tmp_path / "systems" / "uncovered"
    system.mkdir(parents=True)
    (system / "00-system.bid").write_text("system uncovered\nopen\n  cover\n  1S  S 5+\n")
    program, _ = read_sources(system)
    [o] = _run(Runner(program), tmp_path, "case c\n  1S present\n  1S shows S 5+\n")
    assert len(o.failures) == 1
    assert "the compiler reports at the opening: `cover` fails" in o.failures[0]


def test_known_marks_a_deviation_without_hiding_it(tmp_path):
    f = tmp_path / "k.conf"
    f.write_text("case k\n  ref somewhere\n  known not written yet\n  1N present\n")
    [case] = read_cases(f)
    assert case.known == "not written yet" and case.ref == "somewhere"


def test_cases_live_beside_the_system(tmp_path):
    system = tmp_path / "sys"
    (system / "conformance").mkdir(parents=True)
    (system / "conformance" / "a.conf").write_text("case one\n  1N present\n")
    (system / "conformance" / "b.conf").write_text("case two\n  1S present\n")
    assert [c.title for c in load_cases(system)] == ["one", "two"]
    assert load_cases(tmp_path / "nowhere") == []


def _system(root, name, **files):
    (root / name / "conformance").mkdir(parents=True)
    for f, text in files.items():
        (root / name / "conformance" / f"{f}.conf").write_text(text)
    return root / name


def test_include_runs_another_systems_cases_less_the_excepted(tmp_path):
    _system(tmp_path, "base", a="case one\n  1N present\ncase two\n  1S present\n")
    derived = _system(
        tmp_path, "derived", a="case own\n  1H present\n", b="include base\n  except two\n"
    )
    cases = load_cases(derived)
    assert [c.title for c in cases] == ["own", "one"]
    assert str(cases[1].loc) == "base/conformance/a.conf:1"


def test_an_except_must_name_a_case(tmp_path):
    _system(tmp_path, "base", a="case one\n  1N present\n")
    derived = _system(tmp_path, "derived", a="include base\n  except none such\n")
    with pytest.raises(SourceError, match="no case 'none such'"):
        load_cases(derived)


def test_an_include_cycle_is_an_error(tmp_path):
    _system(tmp_path, "a", x="include b\n")
    _system(tmp_path, "b", x="include a\n")
    with pytest.raises(SourceError, match="includes itself"):
        load_cases(tmp_path / "a")
