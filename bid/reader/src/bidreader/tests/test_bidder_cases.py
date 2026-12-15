"""A compiled system, as `bidc emit` writes it, answers as `bidc bid` does at
every position of `mini` and every call made there: the cases
`lake exe bidcases` writes."""

from __future__ import annotations

import os
import shutil
import subprocess
from pathlib import Path

from bidreader.bid import segments_of
from bridgetypes.calls import parse_call
from bridgetypes.cards import Card

from .conftest import MINI, emit, mini


def bidcases() -> str:
    """The case writer beside the `bidc` the tests run."""
    found = shutil.which(os.environ.get("BIDC", "bidc"))
    if found is None:
        raise RuntimeError("no bidc to find bidcases beside")
    return str(Path(found).parent / "bidcases")


def test_the_python_bidder_makes_every_call_bidc_makes(tmp_path):
    cases = tmp_path / "cases.tsv"
    py, _ = emit(tmp_path)
    subprocess.run([bidcases(), str(MINI), str(cases)], check=True, capture_output=True)
    bidder = mini(py)
    lines = [line.split("\t") for line in cases.read_text().splitlines() if line]
    assert len(lines) > 50
    differ = []
    for auction, hand, want in lines:
        call = bidder.bid([parse_call(s) for s in segments_of(auction)], map(Card, hand.split()))
        got = "P" if call is None else call.segment
        if got != want:
            differ.append((auction, hand, want, got))
    assert differ == []
