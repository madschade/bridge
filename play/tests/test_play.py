"""Tests for the engine's laws, the language, the compiler's proofs and the
runtime's contract.

The proofs matter most: a coverage or look-ahead check that passes when it
should fail turns an unsound strategy into a trusted one.
"""

from __future__ import annotations

import json
import re
import shutil
import subprocess
from pathlib import Path

import pytest

from bridgetypes.cards import Card
from bridgetypes.seats import Seat
from bridgetypes.suits import Suit
from playc.cli import editor
from playc.cli.editor import GRAMMAR
from playc.cli.main import main
from playc.conformance import generate, verify
from playc.core import facts
from playc.core.cards import (
    BOARD_SEATS,
    DECK,
    board_seed,
    deal_board,
    parse_deal,
    random_deal,
)
from playc.core.compile import Compiled, cells, check, compile_strategy, discover, resolve
from playc.core.engine import Contract, PlayError, Table, Trick, View, Visibility
from playc.core.facts import sample_deal, situation, voids
from playc.core.lang import CLAUSES, parse_strategy
from playc.core.lines import SourceError, read_nodes
from playc.core.rng import Rng
from playc.export import typescript
from playc.export.strategy import to_json
from playc.runtime.bot import Bot, BotPlayer, play_out

STRATEGIES = Path(__file__).resolve().parents[1] / "strategies"

DEAL = parse_deal("N:AKQJ.AKQ.AKQ.AKQ 432.432.432.5432 T98.T98.T98.T987 765.J765.J765.J6")


def strategy(src: str):
    s = parse_strategy([read_nodes(src, "t.play")])
    s.visibility = s.visibility or Visibility.SEAT
    return s


def errors(src: str) -> list[str]:
    return [d.message for d in check(strategy(src)) if d.level == "error"]


def bot(src: str) -> Bot:
    s = strategy(src)
    assert not [d for d in check(s) if d.level == "error"]
    return Bot(to_json(Compiled(s, {s.id: s})))


def shipped(sid: str) -> Bot:
    return Bot(to_json(compile_strategy(STRATEGIES, sid)))


# --- the engine --------------------------------------------------------------


def test_must_follow_suit():
    t = Table(DEAL, Contract.parse("3N", "S"))
    t.apply(Card("H5"))  # West leads
    with pytest.raises(PlayError):
        t.apply(Card("SA"))  # North holds hearts


def test_leader_is_left_of_declarer():
    t = Table(DEAL, Contract.parse("3N", "S"))
    assert t.to_play == "W"


def test_trump_wins_and_winner_leads():
    trick = Trick(Seat.NORTH, (Card("HA"), Card("S2"), Card("HK"), Card("HQ")))
    assert trick.winner(Suit.SPADES) == ("E", "S2")
    assert trick.winner(None) == ("N", "HA")


def test_declarer_chooses_for_dummy():
    t = Table(DEAL, Contract.parse("3N", "S"))
    t.apply(Card("H5"))  # West leads
    assert t.to_play == "N" and t.player == "S"
    with pytest.raises(PlayError):
        t.view(Seat.NORTH)


def test_seat_view_hides_hands_and_shows_dummy_after_the_lead():
    t = Table(DEAL, Contract.parse("3N", "S"))
    assert set(t.view(Seat.WEST).hands) == {"W"}
    t.apply(Card("H5"))
    v = t.view(Seat.SOUTH)
    assert set(v.hands) == {"N", "S"}
    assert v.to_play == "N"
    assert set(t.view(Seat.SOUTH, Visibility.ALL).hands) == set(Seat)


def test_log_replays_to_the_same_table():
    t = Table(random_deal(Rng(3)), Contract.parse("4S", "N"))
    rng = Rng(9)
    for _ in range(30):
        t.apply(rng.choice(t.legal()))
    again = Table.from_log(json.loads(json.dumps(t.to_log())))
    assert again.view(again.player, Visibility.ALL) == t.view(t.player, Visibility.ALL)


def test_view_round_trips_through_json():
    t = Table(DEAL, Contract.parse("3N", "S"))
    t.apply(Card("H5"))
    v = t.view(Seat.SOUTH)
    assert View.from_json(json.loads(json.dumps(v.to_json()))) == v


# --- the generator ---------------------------------------------------------


def test_rng_is_splitmix64():
    # The reference SplitMix64 output for seed 0.
    assert Rng(0).next_u64() == 0xE220A8397B1DCDAF


# --- facts -------------------------------------------------------------------


def view_after(*cards: str, contract: str = "3N", player_vis=Visibility.SEAT) -> View:
    t = Table(DEAL, Contract.parse(contract, "S"))
    for c in cards:
        t.apply(Card(c))
    return t.view(t.player, player_vis)


def test_masters_are_the_highest_unplayed_of_their_suit():
    v = view_after("H5", "HA", "H2", "H8")  # N wins, N to lead; S sees N and S
    assert facts.masters(v, set(v.hand)) == {"SA", "HK", "DA", "CA"}


def test_heading_finds_runs():
    assert facts.heading(
        {Card("SK"), Card("SQ"), Card("SJ"), Card("S2"), Card("HQ"), Card("HJ")}, 3
    ) == {Card("SK")}


def test_could_hold_respects_voids():
    # West leads clubs, North wins three rounds, and West shows out on the third.
    v = view_after("CJ", "CA", "C2", "C7", "CK", "C3", "C8", "C6", "CQ", "C4", "C9", "S5")
    assert v.player == "S" and v.to_play == "N"
    assert not any(c[0] == "C" for c in facts.could_hold(v, Seat.WEST))
    assert "C5" in facts.could_hold(v, Seat.EAST)
    assert facts.could_hold(v, Seat.NORTH) == set(v.hands[Seat.NORTH])


# --- sampling ----------------------------------------------------------------


def test_samples_respect_shown_out_suits():
    t = Table(DEAL, Contract.parse("3N", "S"))
    for card in map(Card, ("H5", "HA", "H2", "H8", "CA", "C2", "C7", "CJ", "SA")):
        t.apply(card)
    v = t.view(Seat.EAST)
    for i in range(30):
        deal = sample_deal(v, Rng(i))
        assert all(len(deal[s]) == len(t.remaining[s]) for s in Seat)
        assert deal[Seat.EAST] == v.hands[Seat.EAST]
        assert {c for h in deal.values() for c in h} == {c for h in t.remaining.values() for c in h}


def test_voids_are_read_from_the_play():
    v = View(
        Contract.parse("4S", "S"),
        Seat.NORTH,
        Seat.SOUTH,
        Visibility.SEAT,
        {},
        (Trick(Seat.WEST, (Card("HA"), Card("C2"), Card("H3"), Card("H4"))),),
        Trick(Seat.WEST),
        0,
        1,
    )
    assert voids(v)[Seat.NORTH] == {"H"}


def test_what_each_seat_has_played_led_and_discarded():
    # 4S by South. West leads a heart, North ruffs; North leads a club, East
    # discards a diamond.
    v = View(
        Contract.parse("4S", "S"),
        Seat.SOUTH,
        Seat.SOUTH,
        Visibility.SEAT,
        {},
        (Trick(Seat.WEST, (Card("HA"), Card("S2"), Card("H3"), Card("H4"))),),
        Trick(Seat.NORTH, (Card("C5"), Card("D9"))),
        1,
        0,
    )
    seat = facts.SEAT_SETS
    assert seat["played-by"](v, Seat.NORTH) == {"S2", "C5"}
    assert seat["led-by"](v, Seat.WEST) == {"HA"} and seat["led-by"](v, Seat.NORTH) == {"C5"}
    assert seat["discarded-by"](v, Seat.NORTH) == set()  # a ruff is not a discard
    assert seat["discarded-by"](v, Seat.EAST) == {"D9"}
    assert facts.picked(v, {Card("C5"), Card("HA"), Card("H4")}, "earliest", 1) == {Card("HA")}
    assert facts.picked(v, {Card("C5"), Card("HA"), Card("H4"), Card("SA")}, "latest", 1) == {
        Card("C5")
    }
    assert facts.picked(v, {Card("SA")}, "earliest", 1) == set()  # never played


# --- the language ------------------------------------------------------------


def test_expressions_parse_to_what_was_written():
    s = strategy("""
strategy t
def contest   not partner-winning, any legal winning
on any
  play 4th highest hand in longest-side when count hand in longest-side >= 4, contest
  play lowest legal else
""")
    rule = s.situations[0].rules[0]
    assert rule.cards == {
        "pick": "highest",
        "n": 4,
        "of": {"in": {"suit": "longest-side"}, "of": {"set": "hand"}},
    }
    assert rule.when == {
        "and": [
            {
                "cmp": ">=",
                "args": [
                    {"count": {"in": {"suit": "longest-side"}, "of": {"set": "hand"}}},
                    {"num": 4},
                ],
            },
            {
                "and": [
                    {"not": {"test": "partner-winning"}},
                    {"any": {"filter": "winning", "of": {"set": "legal"}}},
                ]
            },
        ]
    }


def test_defs_can_name_cards_numbers_and_tests():
    s = strategy("""
strategy t
def low-side   lowest hand in longest-side
def sure       count ours masters
def keen       sure >= 2
on any
  play low-side when keen
  play lowest legal else
""")
    rule = s.situations[0].rules[0]
    assert rule.cards["pick"] == "lowest"
    assert rule.when is not None
    assert rule.when["cmp"] == ">=" and rule.when["args"][0] == {
        "count": {"filter": "masters", "of": {"set": "ours"}}
    }


def test_it_only_after_maximizing():
    with pytest.raises(SourceError, match="card being judged"):
        strategy("strategy t\non any\n  play legal when count it = 1 else\n")
    strategy("strategy t\non any\n  play legal minimizing rank it else\n")


def test_def_cycle_is_an_error():
    with pytest.raises(SourceError, match="refers to itself"):
        strategy("strategy t\ndef a   b\ndef b   a\non any\n  play legal else\n")


def test_unknown_words_fail_to_parse():
    for line, match in (
        ("play bestest legal else", "expected a set of cards"),
        ("play legal in purple", "expected a suit"),
        ("play legal when lucky", "expected a number"),
        ("play legal when count hand", "expected a comparison"),
        ("play legal chance 120%", "percentage"),
        ("play legal sometimes", "unexpected"),
    ):
        with pytest.raises(SourceError, match=match):
            strategy(f"strategy t\non any\n  {line}\n")
    with pytest.raises(SourceError, match="unknown situation"):
        strategy("strategy t\non dummy\n  play legal else\n")


def test_else_must_always_produce_a_card():
    with pytest.raises(SourceError, match="always produce a card"):
        strategy("strategy t\non any\n  play lowest legal in led else\n")
    with pytest.raises(SourceError, match="always produce a card"):
        strategy("strategy t\non any\n  play legal chance 50% else\n")
    with pytest.raises(SourceError, match="always produce a card"):
        strategy("strategy t\non any\n  play earliest legal else\n")


def test_looking_ahead_needs_a_judgement():
    with pytest.raises(SourceError, match="maximizing"):
        strategy("strategy t\non any\n  play legal\n    looking ahead with t\n")


# --- proofs ------------------------------------------------------------------


def test_uncovered_turns_are_an_error():
    msgs = errors("strategy t\non defender\n  play lowest legal else\n")
    assert any("no rule always produces a card" in m and "declarer" in m for m in msgs)


def test_guarded_filtered_and_chancy_rules_do_not_cover():
    for rule in (
        "play lowest legal when partner-winning",
        "play lowest legal in led",
        "play legal chance 90%",
        "play 2nd lowest legal",
    ):
        assert any(
            "no rule always produces a card" in m for m in errors(f"strategy t\non any\n  {rule}\n")
        )


def test_equally_specific_overlap_is_ambiguous():
    msgs = errors("""
strategy t
on declarer
  play lowest legal else
on leading
  play highest legal else
on any
  play lowest legal else
""")
    assert any("neither is more specific" in m for m in msgs)


def test_rule_after_an_unconditional_one_is_unreachable():
    msgs = errors("strategy t\non any\n  play lowest legal\n  play highest legal else\n")
    assert any("unreachable" in m for m in msgs)


def test_a_seat_strategy_must_imagine_before_looking_ahead():
    src = (
        "strategy t\non any\n  play legal maximizing tricks-for-us else\n    looking ahead with t\n"
    )
    assert any("cannot play on" in m for m in errors(src))
    assert not errors(src + "    imagining 4 deals\n")
    assert not errors(src.replace("strategy t\n", "strategy t\n  visibility all\n"))


def test_look_ahead_must_name_a_strategy():
    src = strategy(
        "strategy t\n  visibility all\non any\n  play legal maximizing tricks-for-us else\n    looking ahead with nobody\n"
    )
    assert any("no strategy 'nobody'" in d.message for d in check(src, {"t"}))


def test_every_turn_kind_is_a_cell():
    # 2 roles x 4 positions x 2 denominations, plus the opening lead in each.
    assert len(cells()) == 18


# --- extends -----------------------------------------------------------------


def test_child_inherits_defs_and_overrides_situations(tmp_path):
    (tmp_path / "parent").mkdir()
    (tmp_path / "parent" / "a.play").write_text("""
strategy parent
def low   lowest legal
on any
  play low else
on leading
  play highest legal else
""")
    (tmp_path / "child").mkdir()
    (tmp_path / "child" / "a.play").write_text("""
strategy child
  extends parent
on leading
  play low when trick = 1
  play legal else
""")
    s = resolve(tmp_path, "child")
    assert [r.cards for sit in s.situations for r in sit.rules] == [
        {"pick": "lowest", "n": 1, "of": {"set": "legal"}},
        {"pick": "lowest", "n": 1, "of": {"set": "legal"}},
        {"set": "legal"},
    ]
    assert not check(s)


def _write(root: Path, files: dict[str, str]) -> Path:
    """Write `strategies/` and `conventions/` under `root`; return `strategies/`."""
    for name, text in files.items():
        path = root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
    return root / "strategies"


AGREEMENT = {
    "conventions/pick/00-agreement.play": "agreement pick\n  default low\nterm card  cards\n",
    "conventions/pick/low.play": "convention low\ndef card  lowest legal\n",
    "conventions/pick/high.play": "convention high\ndef base  legal\ndef card  highest base\n",
}


def test_a_strategy_plays_the_convention_chosen_or_the_default(tmp_path):
    src = _write(
        tmp_path,
        {**AGREEMENT, "strategies/t/a.play": "strategy t\nplays pick\non any\n  play card else\n"},
    )
    assert resolve(src, "t").situations[0].rules[0].cards["pick"] == "lowest"
    s = resolve(src, "t", {"pick": "high"})
    assert s.plays == {"pick": "high"}
    assert s.situations[0].rules[0].cards == {"pick": "highest", "n": 1, "of": {"set": "legal"}}
    with pytest.raises(SourceError, match="no convention 'middle'"):
        compile_strategy(src, "t", {"pick": "middle"})


def test_strategies_see_only_the_terms_and_do_not_define_them(tmp_path):
    files = {
        **AGREEMENT,
        "strategies/t/a.play": "strategy t\nplays pick\non any\n  play base else\n",
    }
    with pytest.raises(SourceError, match="expected a set of cards"):
        resolve(_write(tmp_path, files), "t", {"pick": "high"})
    (tmp_path / "strategies/t/a.play").write_text(
        "strategy t\nplays pick\ndef card  legal\non any\n  play card else\n"
    )
    with pytest.raises(SourceError, match="is a term"):
        resolve(tmp_path / "strategies", "t")
    (tmp_path / "strategies/t/a.play").write_text(
        "strategy t\nplays nope\non any\n  play legal else\n"
    )
    with pytest.raises(SourceError, match="no agreement 'nope'"):
        resolve(tmp_path / "strategies", "t")


@pytest.mark.parametrize(
    ("convention", "error"),
    [
        ("convention odd\ndef other  legal\n", "does not define 'card'"),
        ("convention odd\ndef card  count legal\n", "a cards term of pick, defined as number"),
        ("convention odd\ndef card  lowest mine\n", "cannot read `lowest mine`"),
        ("convention odd\ndef card  legal\non any\n  play legal else\n", "holds `def`s"),
        ("convention even\ndef card  legal\n", "sits in a file for 'odd'"),
    ],
)
def test_a_convention_defines_every_term_from_its_own_defs(tmp_path, convention, error):
    # `lowest mine`: a convention cannot lean on a strategy's `def`.
    src = _write(
        tmp_path,
        {
            **AGREEMENT,
            "conventions/pick/odd.play": convention,
            "strategies/t/a.play": "strategy t\nplays pick\ndef mine  hand\non any\n  play card else\n",
        },
    )
    with pytest.raises(SourceError, match=error):
        resolve(src, "t")


def test_a_child_plays_its_parents_agreements_in_the_rules_it_inherits(tmp_path):
    src = _write(
        tmp_path,
        {
            **AGREEMENT,
            "strategies/parent/a.play": "strategy parent\nplays pick\non any\n  play card else\n",
            "strategies/child/a.play": "strategy child\n  extends parent\n",
        },
    )
    child = resolve(src, "child", {"pick": "high"})
    assert child.plays == {"pick": "high"}
    assert child.situations[0].rules[0].cards["pick"] == "highest"


def test_a_childs_def_means_the_new_thing_in_inherited_rules(tmp_path):
    src = _write(
        tmp_path,
        {
            "strategies/parent/a.play": "strategy parent\ndef card  highest legal\n"
            "on any\n  play card else\n",
            "strategies/child/a.play": "strategy child\n  extends parent\ndef card  lowest legal\n",
        },
    )
    assert resolve(src, "child").situations[0].rules[0].cards["pick"] == "lowest"


def test_extends_cycle_is_an_error(tmp_path):
    for a, b in (("x", "y"), ("y", "x")):
        (tmp_path / a).mkdir()
        (tmp_path / a / "a.play").write_text(f"strategy {a}\n  extends {b}\n")
    with pytest.raises(SourceError, match="loops"):
        resolve(tmp_path, "x")


# --- the runtime -------------------------------------------------------------


def test_first_applicable_rule_wins_and_says_why():
    b = bot("""
strategy t
on any
  play highest legal in led
    why High.
  play lowest legal else
""")
    d = b.choose(view_after("H5"), Rng(0))  # North, following hearts
    assert d.card == "HA" and d.why == "High."


def test_maximizing_judges_every_candidate():
    b = bot("strategy t\non any\n  play legal minimizing rank it else\n")
    d = b.choose(view_after("H5"), Rng(0))
    assert d.card == "HQ" and d.values == {"HQ": 12, "HK": 13, "HA": 14}


def test_chance_follows_a_rule_that_share_of_the_time():
    b = bot("strategy t\non any\n  play highest legal chance 25%\n  play lowest legal else\n")
    v = view_after("H5")
    highs = sum(b.choose(v, Rng(i)).card == "HA" for i in range(400))
    assert 70 < highs < 130


def _minimax(t: Table, us: str) -> int:
    """Tricks `us` (a side) ends with when both sides play perfectly from here."""
    if t.done:
        winners = [tr.winner(t.contract.trump) for tr in t.tricks]
        return sum(1 for w in winners if w is not None and side_of(w[0]) == us)
    results = []
    for c in t.legal():
        t.apply(c)
        results.append(_minimax(t, us))
        t.undo()
    return max(results) if side_of(t.to_play) == us else min(results)


def side_of(seat: str) -> str:
    return "NS" if seat in "NS" else "EW"


@pytest.mark.parametrize("seed", range(6))
def test_double_dummy_looks_to_the_end_like_minimax(seed):
    b = shipped("double-dummy")
    t = Table(random_deal(Rng(seed)), Contract.parse(["3N", "4S", "5D"][seed % 3], "S"))
    rng = Rng(seed + 100)
    while len(t.tricks) < 10:  # three tricks left
        t.apply(rng.choice(t.legal()))
    for _ in range(seed % 4):  # and partway into the trick
        t.apply(rng.choice(t.legal()))
    d = b.choose(t.view(t.player, Visibility.ALL), Rng(0))
    us = side_of(t.player)
    for card, value in d.values.items():
        t.apply(card)
        assert value == _minimax(t, us), card
        t.undo()
    assert d.values[d.card] == _minimax(t, us)


def test_situation_of_the_opening_lead():
    t = Table(DEAL, Contract.parse("4H", "S"))
    assert situation(t.view(Seat.WEST)) == {
        "role": "defender",
        "position": 1,
        "denom": "trumps",
        "opening": True,
    }


# --- the shipped strategies --------------------------------------------------


@pytest.mark.parametrize("sid", discover(STRATEGIES))
def test_shipped_strategies_compile_clean(sid):
    assert not compile_strategy(STRATEGIES, sid).diagnostics


@pytest.mark.parametrize("sid", ["random", "basic", "beginner"])
def test_shipped_strategies_play_whole_hands(sid):
    b = shipped(sid)
    for n in range(5):
        seats = {s: BotPlayer(b, Rng(n * 4 + i)) for i, s in enumerate(Seat)}
        t = play_out(Table(random_deal(Rng(n)), Contract.parse("4S", "S")), seats)
        assert t.done and t.won_by("declarer") + t.won_by("defenders") == 13


@pytest.mark.parametrize("sid", ["random", "basic", "beginner", "rollout"])
def test_conformance_round_trips(sid):
    b = shipped(sid)
    cases = json.loads(json.dumps(generate(b, deals=2, per_deal=3)))
    assert cases["cases"] and not verify(b, cases)


# --- the compiled TypeScript ----------------------------------------------------

#: Whole hands each strategy plays in both runtimes: double-dummy is slow in
#: Python, so it plays one.
HANDS = {"random": 3, "beginner": 3, "basic": 3, "rollout": 2, "double-dummy": 1}
CONTRACTS = ["3N", "4S", "2H", "6D", "1C"]

needs_node = pytest.mark.skipif(shutil.which("node") is None, reason="node is not on PATH")


@pytest.fixture(scope="module")
def compiled_ts(tmp_path_factory) -> Path:
    out = tmp_path_factory.mktemp("out")
    modules = {}
    for sid in discover(STRATEGIES):
        c = compile_strategy(STRATEGIES, sid)
        for other, strategy in c.library.items():
            modules.setdefault(other, Compiled(strategy, c.library))
    typescript.write(out, modules, fresh=True)
    return out / "ts"


def _python_hands(sid: str, n: int) -> list[list[str]]:
    b = shipped(sid)
    hands = []
    for i in range(n):
        rng = Rng(i)
        table = Table(
            random_deal(rng),
            Contract.parse(CONTRACTS[i % len(CONTRACTS)], tuple(Seat)[i % len(Seat)]),
        )
        seats = {s: BotPlayer(b, rng.fork()) for s in Seat}
        hands.append(play_out(table, seats).plays)
    return hands


@needs_node
@pytest.mark.parametrize("sid", list(HANDS))
def test_typescript_plays_whole_hands_card_for_card(sid, compiled_ts):
    """Conformance checks single turns; this plays every card of whole hands,
    look-aheads and imagined deals included, and the two runtimes must agree
    on every one."""
    script = compiled_ts / f"hands-{sid}.ts"
    script.write_text(
        f"""
import {{ Contract, Rng, SEATS, Table, playOut, randomDeal }} from './runtime.ts'
import {{ strategies }} from './index.ts'
const s = strategies[{json.dumps(sid)}]
const contracts = {json.dumps(CONTRACTS)}
const hands = []
for (let i = 0; i < {HANDS[sid]}; i++) {{
  const rng = new Rng(i)
  const c = contracts[i % contracts.length]
  const table = new Table(randomDeal(rng), new Contract(+c[0], c[1], SEATS[i % 4]))
  const seats = {{}}
  for (const seat of SEATS) seats[seat] = {{ strategy: s, rng: rng.fork() }}
  hands.push(playOut(table, seats).plays)
}}
console.log(JSON.stringify(hands))
"""
    )
    run = subprocess.run(["node", str(script)], capture_output=True, text=True, check=False)
    assert run.returncode == 0, run.stderr
    assert json.loads(run.stdout) == _python_hands(sid, HANDS[sid])


@needs_node
def test_every_expression_form_means_the_same_in_typescript(tmp_path):
    """A strategy using every form of expression, compiled to TypeScript and
    held to conformance cases the Python runtime generates."""
    src = """strategy every
on any
  play lowest (legal not-in trumps except (hand in suit-of (highest trick))) when not partner-winning, count (possible lho in led) >= 1, rank (highest (theirs masters)) < 14, tricks-needed - tricks-for-us != 0, no (dummy above (played below trick))
  play 2nd highest legal in longest when opponents-winning, any (unseen honours), trick <= 8
  play legal minimizing rank it * 2 - count (hand heading 2) + tricks-left when any (legal winning)
  play highest legal in shortest-side when tricks-for-them > 2
  play legal in suit-of (earliest led-by partner) when rank (latest discarded-by lho) >= 7, any (2nd latest played-by me)
  play lowest legal else
"""
    s = strategy(src)
    errs = [d for d in check(s) if d.level == "error"]
    assert not errs, errs
    compiled = Compiled(s, {s.id: s})
    cases = generate(Bot(to_json(compiled)), deals=20, per_deal=6)
    (tmp_path / "every").mkdir()
    (tmp_path / "every" / "conformance.json").write_text(json.dumps(cases, indent=1))
    typescript.write(tmp_path, {s.id: compiled}, fresh=True)
    run = subprocess.run(
        ["node", str(typescript.CONFORM), str(tmp_path)],
        capture_output=True,
        text=True,
        check=False,
    )
    assert run.returncode == 0, run.stdout + run.stderr
    assert "PASS  every (ts)" in run.stdout


# --- the editor grammar ------------------------------------------------------


def _words(rule: dict) -> set[str]:
    text = json.dumps(rule)
    return {w for g in re.findall(r"\(\?<!\[\\\\w-\]\)\(([^)]*)\)", text) for w in g.split("|")}


def test_grammar_knows_exactly_the_language():

    repo = json.loads(GRAMMAR.read_text())["repository"]
    assert _words(repo["situations"]) == set(CLAUSES)
    assert _words(repo["sets"]) == {*facts.SETS, *facts.SEAT_SETS, "it"}
    assert _words(repo["filters"]) == {
        *facts.PLAIN_FILTERS,
        *facts.SUIT_FILTERS,
        *facts.SET_FILTERS,
        *facts.NUMBER_FILTERS,
    }
    assert _words(repo["picks"]) == set(facts.PICKS)
    assert _words(repo["suits"]) == {*facts.SUITS_NAMED, "suit-of"}
    assert _words(repo["numbers"]) == {*facts.NUMBERS, "count", "rank"}
    assert _words(repo["tests"]) == set(facts.CONDITIONS)
    assert _words(repo["seats"]) == set(facts.SEAT_WORDS)


def test_editor_install_links_and_only_removes_its_own(tmp_path):

    editor.install("vscode", tmp_path)
    dest = editor.target("vscode", tmp_path)
    assert dest.is_symlink() and dest.resolve() == editor.EXTENSION.resolve()
    editor.uninstall("vscode", tmp_path)
    assert not dest.exists()
    dest.mkdir()
    with pytest.raises(SourceError, match="not this extension"):
        editor.uninstall("vscode", tmp_path)


# --- rebuilding only when something changed ------------------------------------


def test_build_skips_when_nothing_changed(tmp_path, capsys):

    src, out = tmp_path / "strategies", tmp_path / "out"
    for sid in ("random", "basic"):
        shutil.copytree(STRATEGIES / sid, src / sid)
    shutil.copytree(STRATEGIES.parent / "conventions", tmp_path / "conventions")

    def build(*extra: str) -> str:
        assert main(["--src", str(src), "build", "--out", str(out), *extra]) == 0
        return capsys.readouterr().out

    assert "up to date" not in build()
    assert "up to date" in build()
    # A changed strategy or convention, a missing output, or --rebuild: built again.
    play = src / "basic" / "00-strategy.play"
    play.write_text(play.read_text() + "\n# a comment\n")
    assert "up to date" not in build()
    signals = tmp_path / "conventions" / "signals" / "standard.play"
    signals.write_text(signals.read_text() + "\n# a comment\n")
    assert "up to date" not in build()
    (out / "ts" / "basic.ts").unlink()
    assert "up to date" not in build()
    assert "up to date" not in build("--rebuild")
    # One strategy always builds, and a full build afterwards is not fooled.
    assert "up to date" not in build("basic")
    assert "up to date" not in build()


def test_a_board_is_the_deal_and_dealer_the_website_gives_its_seed():
    dealer, hands = deal_board(42)
    assert dealer == "E"
    assert hands[Seat.WEST] == (
        "C4",
        "C8",
        "D2",
        "D3",
        "DQ",
        "DA",
        "HT",
        "HJ",
        "S4",
        "S6",
        "ST",
        "SQ",
        "SA",
    )
    assert sorted(c for h in hands.values() for c in h) == sorted(DECK)
    assert [deal_board(s)[0] for s in range(4)] == list(BOARD_SEATS)
    assert deal_board(2**32 + 5) == deal_board(5)


def test_a_board_seed_gives_the_dealer_asked_for():
    for dealer in BOARD_SEATS:
        for rand in (0, 1, 7, 2**32 - 1):
            seed = board_seed(dealer, rand)
            assert 0 < seed < 2**32 and deal_board(seed)[0] == dealer
