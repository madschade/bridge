"""The corpus: built a chunk at a time, resumed, and read back as the solver sees it."""

from __future__ import annotations

from bridgesim.core.dd import declarer_tricks
from bridgetypes.contract import Contract
from bridgetypes.deal import board_deal
from bridgetypes.seats import Seat
from bridgetypes.suits import Strain
from deals.core import corpus


def test_corpus_builds_resumes_and_matches_the_solver(tmp_path):
    path = tmp_path / "deals.db"
    assert corpus.build(3, 5, path=path) == 3
    assert corpus.build(5, 5, path=path) == 2
    with corpus.Corpus(path) as c:
        assert len(c) == 5
        boards = list(c.boards(5))
        assert [b.board for b in boards] == [1, 2, 3, 4, 5]
        for b in boards:
            assert b.deal == board_deal(5, b.board)[0]
            for contract in (
                Contract(3, Strain.NOTRUMP, Seat.SOUTH),
                Contract(4, Strain.SPADES, Seat.EAST),
            ):
                assert b.declarer_tricks(contract) == declarer_tricks(b.deal, contract)
        assert c.board(9, 5) is None
        assert c.db.execute("SELECT dealer, vul FROM deals WHERE board = 2").fetchone() == (
            "E",
            "NS",
        )
