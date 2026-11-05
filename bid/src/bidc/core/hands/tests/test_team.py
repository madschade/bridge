"""Partnership totals, as bounds on this hand."""

from __future__ import annotations

from bidc.core.hands.constraints.constraint import Constraint
from bidc.core.hands.constraints.range import Range
from bidc.core.hands.models import Bounds, Spread
from bidc.core.hands.team import Reading, team_hcp, team_length, team_sp
from bridgetypes.by_suit import BySuit

# Partner opened a 15-17 notrump with at least two of every suit.
NOTRUMP = Bounds(
    Spread(15, 17, 16),
    BySuit(2, 2, 2, 2),
    BySuit(*[Spread(15, 22, 17)] * 4),
)


def test_a_reading_picks_least_most_or_middle():
    s = Spread(15, 17, 16)
    assert [r.of(s) for r in Reading] == [15, 17, 16]
    assert Reading("") is Reading.LEAST and Reading("max") is Reading.MOST


def test_team_hcp_takes_off_what_partner_holds():
    assert team_hcp(NOTRUMP, Reading.LEAST, Range(25, None)).to_json() == {"hcp": {"min": 10}}
    assert team_hcp(NOTRUMP, Reading.MOST, Range(25, None)).to_json() == {"hcp": {"min": 8}}


def test_a_total_partner_already_covers_is_no_bound():
    assert team_hcp(NOTRUMP, Reading.LEAST, Range(15, None)) == Constraint.any()


def test_team_length_takes_off_partners_fewest():
    assert team_length(NOTRUMP, "S", Range(8, None)).to_json() == {"length": {"S": {"min": 6}}}


def test_team_sp_reads_partner_in_the_narrower_unit():
    # HCP 15-17 is narrower than support points 15-22, so HCP is what counts.
    assert team_sp(NOTRUMP, "H", Reading.LEAST, Range(25, None)).to_json() == {
        "supportPoints": {"trump": "H", "min": 10}
    }
