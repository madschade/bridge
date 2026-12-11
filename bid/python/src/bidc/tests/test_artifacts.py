"""Tests for the compiled artifacts.

`core/tests/test_expand.py` checks that the proof obligations fire. This file checks the
other half: that what gets *written* is valid, self-consistent, and in the
documented row format. A compiler that proves a beautiful graph and then emits a
malformed one has done nothing.

The structural invariants of the emitted rows (reachability, legality, how
leaves end, and that the matcher can act on every rule) are asserted here
rather than left to a report someone has to read.
"""

from __future__ import annotations

import json
import sqlite3

import pytest

from bidc.cli.stats import path_totals
from bidc.core.expand import Expander, compile_program
from bidc.core.graph import Speaker
from bidc.core.hands.constraints.bound import Bound
from bidc.core.hands.constraints.constraint import Constraint, bounding
from bidc.core.hands.constraints.range import Range
from bidc.core.hands.metrics import HCP
from bidc.core.lang.sources import read_sources
from bidc.core.parallel import compile_parallel
from bidc.export.db import write_db
from bidc.export.graph import emit_graph
from bidc.export.rows import FlatRows, emit_flat, parent_of, write_json_lines
from bidc.export.write import write_all
from bidc.tests.support import MINI
from bridgetypes.artifacts import Graph, Row
from bridgetypes.auction import Auction, parse_path
from bridgetypes.calls import parse_call

#: Exactly the fields a `bids.json` row may carry. Anything else would be a
#: change to the output format.
NODE_ROW_KEYS = {
    "path",
    "call",
    "when",
    "priority",
    "display",
    "promises",
    "denies",
    "why",
    "followUp",
    "conventionId",
    "instruction",
}
REQUIRED_KEYS = {"path", "call", "when", "display", "promises"}

#: Exactly the keys a consumer evaluates in `when`. Any other key would be
#: ignored at run time, making the compile-time proof meaningless.
WHEN_KEYS = {
    "hcp",
    "totalPoints",
    "supportPoints",
    "ruleOf20",
    "length",
    "shortness",
    "doubletons",
    "aces",
    "kings",
    "top",
    "ak",
    "sideAk",
    "longer",
    "anyOf",
    "allOf",
    "notes",
}


@pytest.fixture(scope="session")
def rows(compiled) -> list[Row]:
    out, truncated = emit_flat(compiled)
    assert truncated is None, "the fixture system should not hit the expansion cap"
    return out


@pytest.fixture(scope="session")
def app_rows(rows) -> list[Row]:
    """The rows a consumer reads: `bids.json`, with nothing added or withheld."""
    return rows


@pytest.fixture(scope="session")
def dag(compiled, program) -> Graph:
    return emit_graph(compiled, program)


# --- the flat rows: format conformance ------------------------------------


def test_every_row_has_the_required_fields(app_rows):
    for r in app_rows:
        assert set(r) >= REQUIRED_KEYS, f"{r.get('path')} is missing fields"


def test_no_row_carries_a_field_the_app_does_not_know(app_rows):
    for r in app_rows:
        extra = set(r) - NODE_ROW_KEYS
        assert not extra, f"{r['path']} has unknown field(s) {extra}"


def test_field_types_match_the_schema(app_rows):
    for r in app_rows:
        assert isinstance(r["path"], str) and r["path"]
        assert isinstance(r["when"], dict)
        assert isinstance(r["promises"], list)
        assert all(isinstance(p, str) for p in r["promises"])
        assert isinstance(r["display"], str) and r["display"]
        if "denies" in r:
            assert isinstance(r["denies"], list)
        if "priority" in r:
            assert isinstance(r["priority"], int)


def test_call_objects_are_well_formed(app_rows):
    for r in app_rows:
        call = r["call"]
        assert call["kind"] in {"bid", "pass", "double", "redouble"}
        if call["kind"] == "bid":
            assert 1 <= call["level"] <= 7
            assert call["strain"] in {"C", "D", "H", "S", "N"}
        else:
            assert set(call) == {"kind"}


def test_the_call_object_agrees_with_the_last_path_segment(app_rows):
    """The path is how a consumer addresses a node; a mismatch would route a
    lookup to the wrong rule."""
    for r in app_rows:
        segment = r["path"].rsplit("/", 1)[-1]
        assert parse_call(segment).to_json() == r["call"], r["path"]


def test_when_uses_only_keys_the_matcher_evaluates(app_rows):
    def check(when: dict, path: str) -> None:
        extra = set(when) - WHEN_KEYS
        assert not extra, f"{path} has un-evaluatable `when` key(s) {extra}"
        for sub in when.get("anyOf", []):
            check(sub, path)
        for group in when.get("allOf", []):
            check(group, path)

    for r in app_rows:
        check(r["when"], r["path"])


def test_paths_are_unique(rows):
    paths = [r["path"] for r in rows]
    assert len(paths) == len(set(paths))


# --- structural invariants -----------------------------------------------


def test_every_row_is_reachable_from_a_root(rows):
    """Invariant A. A consumer groups rows by parent path, so a row whose parent
    is absent is unreachable along with its whole subtree."""
    known = {r["path"] for r in rows}
    for r in rows:
        parent = parent_of(r["path"])
        assert parent == "" or parent in known, f"{r['path']} has no parent row"


def test_every_path_is_a_legal_call_sequence(rows):
    """Invariant B. Re-derived from the laws of bridge, independently of however
    the expander decided to walk."""
    for r in rows:
        segments = r["path"].split("/")
        auction = Auction()
        for seg in segments:
            call = parse_call(seg)
            assert auction.is_legal(call), f"{r['path']} is not a legal auction"
            auction = auction.then(call)


def test_every_leaf_is_either_a_finished_auction_or_a_recorded_gap(compiled, gaps):
    """Invariant C. A leaf is one of exactly three things: an auction that really
    ended, a pass before anyone has opened (the next seat is at the root again),
    or a position the system does not describe — and that last kind must appear
    in the compiler's gap report. A leaf that stops for none of these reasons is
    an auction trailing off for no stated cause.

    Asserted on the DAG rather than the flat expansion: a gap is recorded once per
    distinct state, while the expansion repeats a shared leaf at every path that
    reaches it.
    """
    unexplained = []
    for n in compiled.nodes.values():
        if n.children:
            continue
        if parse_path(n.sample_path).finished or parse_path(n.sample_path).only_passes:
            continue
        if n.sample_path in gaps:
            continue
        unexplained.append(n.sample_path)
    assert not unexplained, (
        f"{len(unexplained)} leaf/leaves stop without being reported, "
        f"e.g. {sorted(unexplained)[:3]}"
    )


def test_the_gap_count_matches_what_the_report_claims(compiled, gaps):
    """The number in the warning has to be the number of gaps in the graph, or
    the report is decoration."""
    reported = [d for d in compiled.warnings if "have no rule" in d.message]
    assert len(reported) == 1
    claimed = int(reported[0].message.split()[0])
    assert claimed == len(gaps)


def test_our_own_calls_carry_a_rule_the_matcher_can_act_on(rows):
    """Invariant D. An empty `when` matches every hand, so an empty rule
    swallows everything and the matcher cannot tell it from its siblings.

    Two exemptions, both real. A node that is its parent's only child has no
    sibling to be distinguished from — completing a Jacoby transfer is the
    standard case. And a deliberate catch-all is fine *provided* its `priority`
    is strictly below every sibling's, because the highest-priority match wins,
    so it is reached only once nothing else has matched. What is not
    fine is an empty rule that ties with a sibling, where the tie falls to file
    order.
    """
    siblings: dict[str, list[dict]] = {}
    for r in rows:
        siblings.setdefault(parent_of(r["path"]), []).append(r)

    offenders = []
    for r in rows:
        # Checked at every seat: the opponents' calls carry rules too, so
        # exempting them would hide a hole on half the graph.
        if r["when"]:
            continue
        peers = [s for s in siblings[parent_of(r["path"])] if s is not r]
        if not peers:
            continue  # forced call: nothing to distinguish it from
        mine = r.get("priority") or 0
        if mine < min((s.get("priority") or 0) for s in peers):
            continue  # a catch-all the matcher reaches last, by rule
        offenders.append(r["path"])
    assert not offenders, f"empty rule the matcher cannot resolve: {offenders[:5]}"


def test_an_opponents_call_carries_the_rule_that_produced_it(rows):
    """Both sides bid the same system, so their calls come from the same rules —
    and the constraint on one describes the hand that made it, same as ours.

    The constraint is the only record of what their bid showed, which is
    precisely what a player reads a bidding sheet to learn — a 15-18 balanced
    overcall should say so. A consumer only evaluates `when` at the user's own
    seat, so it is never tested against the wrong hand.

    A proportion rather than an absolute, because a bare `else` exports `{}` on
    purpose — it is the branch the matcher takes when nothing else fits, and
    whether it is reached cannot depend on a constraint. The sibling-by-sibling
    form of this is `test_our_own_calls_carry_a_rule_the_matcher_can_act_on`,
    which covers both sides.

    Seats alternate and the graph is written from the dealer's side, so the
    opponents call at even depths.
    """
    theirs = [r for r in rows if (r["path"].count("/") + 1) % 2 == 0 and r["call"]["kind"] == "bid"]
    assert theirs, "no opponent bids at all — the depth parity is wrong"
    withrule = sum(1 for r in theirs if r["when"])
    assert withrule > len(theirs) // 2, (
        f"only {withrule} of {len(theirs)} opponent bids record anything about "
        f"the hand that made them"
    )


def test_our_own_calls_do_carry_a_rule(rows):
    """The mirror of the above: at the dealer's side's seats there has to be
    something for the matcher to evaluate, or the node cannot be chosen."""
    withrule = sum(1 for r in rows if (r["path"].count("/") + 1) % 2 == 1 and r["when"])
    ours = sum(1 for r in rows if (r["path"].count("/") + 1) % 2 == 1)
    assert withrule > ours // 2, f"only {withrule} of {ours} of our calls carry a rule"


def test_seat_is_derivable_so_it_is_not_stored(rows, compiled):
    """The compiler knows whose seat each node is; the artifact does not need to
    be told. If these ever disagree, one of them has the seat wrong."""
    by_path = {n.sample_path: n for n in compiled.nodes.values()}
    for r in rows:
        node = by_path.get(r["path"])
        if node is None:
            continue  # a shared node compiled under a different sample path
        assert (node.kind is Speaker.OPPONENT) == (r["path"].count("/") % 2 == 1)


def test_no_row_promises_something_unsatisfiable(rows):
    """Every emitted rule must admit at least one hand, or the node is
    unreachable and should never have been written."""

    def rebuild(when: dict) -> Constraint:
        out = Constraint.any()
        if "hcp" in when:
            out = bounding(Bound(HCP, Range(when["hcp"].get("min"), when["hcp"].get("max"))))
        if "anyOf" in when:
            choice = Constraint.never()
            for sub in when["anyOf"]:
                choice = choice.disjoin(rebuild(sub))
            out = out.conjoin(choice)
        for group in when.get("allOf", []):
            out = out.conjoin(rebuild(group))
        return out

    for r in rows:
        if r["when"]:
            assert rebuild(r["when"]).satisfiable(), r["path"]


# --- the DAG -------------------------------------------------------------


def test_every_node_is_emitted_including_leaves(dag, compiled):
    """Every compiled node reaches the artifact, leaves included.

    Leaves are most of the graph, and a DAG that references ids it does not
    contain is not something to notice by eye.
    """
    assert len(dag["nodes"]) == len(compiled.nodes)
    leaves = [k for k, v in dag["nodes"].items() if "next" not in v]
    assert leaves, "a finished auction ends in a leaf; there should be many"


def test_every_child_id_exists(dag):
    ids = set(dag["nodes"])
    for key, node in dag["nodes"].items():
        for child in node.get("next", []):
            assert str(child) in ids, f"node {key} points at missing child {child}"
    for root in dag["roots"]:
        assert str(root) in ids


def test_every_node_is_reachable_from_a_root(dag):
    seen: set[str] = set()
    stack = [str(r) for r in dag["roots"]]
    while stack:
        key = stack.pop()
        if key in seen:
            continue
        seen.add(key)
        stack += [str(c) for c in dag["nodes"][key].get("next", [])]
    assert seen == set(dag["nodes"]), "unreachable node(s) emitted"


def test_the_dag_is_acyclic(dag):
    """An auction cannot return to an earlier position, so a cycle would mean
    the sharing key had collapsed two genuinely different states."""
    state: dict[str, int] = {}

    def visit(key: str) -> None:
        mark = state.get(key, 0)
        assert mark != 1, f"cycle through node {key}"
        if mark == 2:
            return
        state[key] = 1
        for child in dag["nodes"][key].get("next", []):
            visit(str(child))
        state[key] = 2

    for root in dag["roots"]:
        visit(str(root))


def test_the_dag_and_the_flat_rows_describe_the_same_graph(dag, rows):
    """Two emitters, one graph. If they disagree, one of them is lying about
    what was compiled."""

    def walk(key: str, prefix: str, out: list[str]) -> None:
        node = dag["nodes"][key]
        path = f"{prefix}/{node['call']}" if prefix else node["call"]
        out.append(path)
        for child in node.get("next", []):
            walk(str(child), path, out)

    paths: list[str] = []
    for root in dag["roots"]:
        walk(str(root), "", paths)
    assert paths == [r["path"] for r in rows]


def test_sharing_actually_happens(compiled, rows):
    """The DAG exists so a subtree reached by several auctions is stored once."""
    assert compiled.reused > 0
    assert len(compiled.nodes) < len(rows)


# --- the SQLite mirror ---------------------------------------------------


@pytest.fixture(scope="session")
def db_path(tmp_path_factory, compiled):
    path = tmp_path_factory.mktemp("db") / "bids.db"
    write_db(path, FlatRows(compiled))
    return path


def test_the_db_holds_every_row(db_path, rows):
    db = sqlite3.connect(db_path)
    try:
        assert db.execute("SELECT COUNT(*) FROM bids").fetchone()[0] == len(rows)
        paths = {p for (p,) in db.execute("SELECT path FROM bids")}
        assert paths == {r["path"] for r in rows}
    finally:
        db.close()


def test_the_db_parent_index_reproduces_the_tree(db_path, rows):
    db = sqlite3.connect(db_path)
    try:
        for path, parent in db.execute("SELECT path, parent_path FROM bids"):
            assert parent == parent_of(path)
    finally:
        db.close()


def test_ordinal_preserves_sibling_display_order(db_path, rows):
    """Sibling order is display order, and it is only carried by file order —
    so an `ORDER BY ordinal` has to reproduce it exactly."""
    expected: dict[str, list[str]] = {}
    for r in rows:
        expected.setdefault(parent_of(r["path"]), []).append(r["path"])

    db = sqlite3.connect(db_path)
    try:
        for parent, children in expected.items():
            got = [
                p
                for (p,) in db.execute(
                    "SELECT path FROM bids WHERE parent_path = ? ORDER BY ordinal",
                    (parent,),
                )
            ]
            assert got == children, f"sibling order lost under {parent!r}"
    finally:
        db.close()


def test_structured_columns_round_trip(db_path, rows):
    """`when`, `promises` and `denies` live as JSON in TEXT columns, so they have
    to survive the trip intact — the db must carry the same rule as the JSON."""
    by_path = {r["path"]: r for r in rows}
    db = sqlite3.connect(db_path)
    try:
        for path, when_json, promises_json, denies_json in db.execute(
            "SELECT path, when_json, promises_json, denies_json FROM bids"
        ):
            row = by_path[path]
            assert json.loads(when_json) == row["when"]
            assert json.loads(promises_json) == row["promises"]
            if denies_json is None:
                assert "denies" not in row
            else:
                assert json.loads(denies_json) == row["denies"]
    finally:
        db.close()


def test_the_db_has_no_column_the_json_lacks(db_path):
    """The mirror is a mirror. A column carrying something `bids.json` does not
    would be a second source of truth, derived by a different code path."""
    db = sqlite3.connect(db_path)
    try:
        columns = {r[1] for r in db.execute("PRAGMA table_info(bids)")}
    finally:
        db.close()
    # `parent_path` and `ordinal` are the two exceptions: both are derived from
    # `path` and sibling order, and exist so a subtree is one indexed lookup.
    derived = {"parent_path", "ordinal"}
    mirrored = {
        "path",
        "call_kind",
        "call_level",
        "call_strain",
        "display",
        "why",
        "followup",
        "convention_id",
        "instruction",
        "priority",
        "when_json",
        "promises_json",
        "denies_json",
    }
    assert columns == derived | mirrored


def test_rebuilding_the_db_clears_the_previous_one(tmp_path, compiled):
    """A stale row surviving a rebuild would be invisible and wrong."""
    path = tmp_path / "bids.db"
    write_db(path, FlatRows(compiled))
    _, second = write_db(path, list(FlatRows(compiled))[:10])
    assert second == 10


# --- determinism ---------------------------------------------------------


def test_compilation_is_deterministic(tmp_path, program):
    """Byte-identical output across runs, so a diff in the artifact always means
    a change in the source."""

    first = emit_graph(compile_program(program), program)
    second = emit_graph(compile_program(program), program)
    assert json.dumps(first, sort_keys=True) == json.dumps(second, sort_keys=True)


def test_the_flat_file_is_one_row_per_line(tmp_path, compiled, rows):
    """The output is kept line-diffable in git and greppable from the shell;
    both depend on exactly one JSON object per line."""
    path = tmp_path / "bids.json"
    write_json_lines(path, FlatRows(compiled))
    lines = path.read_text().splitlines()
    assert lines[0] == "[", lines[0]
    assert lines[-1] == "]", lines[-1]
    for line in lines[1:-1]:
        json.loads(line.rstrip(","))
    assert len(lines) == len(rows) + 2


def test_the_completeness_figures_agree_with_the_flat_expansion(compiled, rows):
    """`bidc stats` counts root-to-leaf auctions by recursion over the DAG; this
    counts them by grouping the flat rows by parent path. Two independent routes
    to the same four numbers.

    Worth asserting because the DAG route is the one people will quote, and it is
    the harder of the two to check by eye: a shared node is reached by many paths,
    so getting the weighting wrong understates the totals in a way that still
    looks plausible. The flat file is the naive expansion, so it cannot make that
    mistake — it can only be cut short by a cap, which is asserted separately.
    """

    kids: dict[str, int] = {}
    for r in rows:
        p = r["path"]
        if "/" in p:
            kids[parent_of(p)] = kids.get(parent_of(p), 0) + 1
    leaves = [r["path"] for r in rows if not kids.get(r["path"])]
    finished = [p for p in leaves if parse_path(p).finished or parse_path(p).only_passes]

    t = path_totals(compiled)
    assert t.positions == len(rows)
    assert t.paths == len(leaves)
    assert t.finished == len(finished)
    assert t.gaps == len(leaves) - len(finished)


def test_a_shared_leaf_is_finished_on_every_path_that_reaches_it(compiled):
    """What makes the DAG count legitimate. `path_totals` decides whether a leaf
    is a finished auction from its `sample_path` alone, which is only sound if
    every path arriving at that node agrees. `State.key()` includes the trailing
    pass count, so it does — this pins that, because if sharing ever stopped
    distinguishing trailing passes the completeness figure would quietly drift
    without any other test noticing."""
    by_node: dict[int, set[bool]] = {}

    def walk(i: int, path: list) -> None:
        node = compiled.nodes[i]
        here = [*path, node.call]
        if not node.children:
            auction = Auction(tuple(here))
            by_node.setdefault(i, set()).add(auction.finished)
            return
        for c in node.children:
            walk(c, here)

    for r in compiled.roots:
        walk(r, [])
    disagree = [i for i, vals in by_node.items() if len(vals) > 1]
    assert not disagree, (
        f"{len(disagree)} shared leaf/leaves are finished on one path and not on "
        f"another, e.g. {[compiled.nodes[i].sample_path for i in disagree[:3]]}"
    )


def test_parallel_compilation_emits_the_same_auctions_as_one_process():
    """One worker per opening must produce exactly the single-process output:
    the same rows in `bids.json` and the same gaps. Node counts may differ —
    subtrees shared between openings are compiled once per worker — but every
    auction, and what each call means, must not."""

    program, _ = read_sources(MINI)
    serial = Expander(program)
    serial.run()
    program, _ = read_sources(MINI)
    parallel = compile_parallel(MINI, program, jobs=2).expander

    a, _ = emit_flat(serial.graph)
    b, _ = emit_flat(parallel.graph)
    assert a == b
    assert sorted(g.position for g in serial.records.gaps) == sorted(
        g.position for g in parallel.records.gaps
    )
    assert [d.message for d in serial.graph.errors] == [d.message for d in parallel.graph.errors]


def test_parallel_with_delegation_matches_serial():
    """A tiny budget makes jobs hand most positions on to further jobs; the
    merged graph must still be the single-process one, node for node."""

    program, _ = read_sources(MINI)
    serial = Expander(program)
    serial.run()
    program, _ = read_sources(MINI)
    run = compile_parallel(MINI, program, jobs=2, budget=3)
    parallel = run.expander

    assert run.jobs_run > len(serial.graph.roots)
    assert run.merge_conflicts == 0
    assert set(parallel.graph.nodes) == set(serial.graph.nodes)
    for i, node in serial.graph.nodes.items():
        assert parallel.graph.nodes[i].children == node.children
    assert sorted(g.position for g in serial.records.gaps) == sorted(
        g.position for g in parallel.records.gaps
    )


def test_streamed_artifacts_match_the_in_memory_documents(compiled, program, rows, tmp_path):
    """`write_all` writes each file as it walks the graph; what it writes must be
    exactly the documents `emit_graph` and `emit_flat` build in memory."""

    stats = write_all(compiled, program, tmp_path)
    assert json.loads((tmp_path / "graph.json").read_text()) == emit_graph(compiled, program)
    assert json.loads((tmp_path / "bids.json").read_text()) == rows
    assert stats.flat_rows == len(rows) and stats.flat_truncated_at is None
    assert stats.db_rows == len(rows)
    assert stats.bytes_flat == (tmp_path / "bids.json").stat().st_size
    assert stats.bytes_graph == (tmp_path / "graph.json").stat().st_size


def test_a_capped_stream_reports_where_it_stopped(compiled, program, rows, tmp_path):

    stats = write_all(compiled, program, tmp_path, cap=5)
    assert stats.flat_rows == 5 and stats.flat_truncated_at == 5
    assert json.loads((tmp_path / "bids.json").read_text()) == rows[:5]
