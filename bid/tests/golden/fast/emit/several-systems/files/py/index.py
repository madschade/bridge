"""Every bidding system bidc compiled, by id. Generated: not to be edited."""

from bidreader.bidder import SystemEntry

SYSTEMS: list[SystemEntry] = [
    SystemEntry(
        id="two",
        title="Mini",
        summary="A test fixture.",
        module=f"{__package__}.two",
        name="Two",
    ),
    SystemEntry(
        id="one",
        title="Mini",
        summary="A test fixture.",
        module=f"{__package__}.one",
        name="One",
    ),
]
