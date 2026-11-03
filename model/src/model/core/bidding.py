"""Bidding many deals side by side, each at its own table.

The auctions advance together, one call each at a time. At every step the calls
of all the seats played by one model are made in one batch; a system's seats
call through its `bidc` bidder, and a passer passes.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass, field
from pathlib import Path

import numpy as np
import torch

from bidc.bidding.choose import Choice
from bridgesim.core.hand import Bidding, Call, contract_of
from bridgesim.core.library import Library
from deals.core.corpus import Board
from score.duplicate import dealer, vulnerable

from .auction import AuctionState
from .encode import CALLS, auction_vector, hand_vector, hands_vector, vul_vector
from .nets import CriticInputs, PlayerInputs, Policy
from .seats import POSITIONS, Seat, Table, identities

#: Where training runs are written; frozen seats are read from here.
RUNS = Path(__file__).resolve().parents[3] / "out" / "runs"

#: As many calls as any auction can need; a longer one is ended with passes.
MAX_AUCTION = 120


class Models:
    """The models seats call with: learners by name, and frozen weights loaded
    once each; and the library that systems' bidders come from."""

    def __init__(
        self, library: Library, learners: dict[str, Policy] | None = None, runs: Path = RUNS
    ) -> None:
        self.library = library
        self.learners = learners or {}
        self.runs = runs
        self._frozen: dict[str, Policy] = {}

    def policy(self, seat: Seat) -> Policy:
        if seat.kind == "learner":
            return self.learners[seat.name]
        if seat.name not in self._frozen:
            path = frozen_path(seat.name, self.runs)
            if not path.is_file():
                raise FileNotFoundError(f"no saved model at {path}")
            self._frozen[seat.name] = Policy.load(path)
        return self._frozen[seat.name]


def frozen_path(name: str, runs: Path = RUNS) -> Path:
    """The weights a `frozen:` seat names: `first-run/a/latest` is
    `first-run/a/latest.pt` under `runs`."""
    return runs / f"{name}.pt"


@dataclass
class LearnerCalls:
    """The calls one learner made, kept for training: a row per call."""

    players: list[PlayerInputs] = field(default_factory=list)
    critics: list[CriticInputs] = field(default_factory=list)
    #: The call made, as an index into `CALLS`, and its probability's log.
    actions: list[np.ndarray] = field(default_factory=list)
    logps: list[np.ndarray] = field(default_factory=list)
    #: The deal each call was made on, as an index into the boards bid, and
    #: whether the learner sat North-South.
    deals: list[np.ndarray] = field(default_factory=list)
    north_south: list[np.ndarray] = field(default_factory=list)

    def __len__(self) -> int:
        return sum(len(a) for a in self.actions)


def bid_boards(
    boards: Sequence[Board],
    tables: Sequence[Table],
    models: Models,
    greedy: bool = False,
    generator: torch.Generator | None = None,
) -> tuple[list[Bidding], dict[str, LearnerCalls]]:
    """Bid each board at its table: the auctions, and each learner's calls.

    Models draw each call from their probabilities, or take the likeliest call
    when `greedy`.
    """
    n = len(boards)
    states = [AuctionState() for _ in range(n)]
    choices: list[list[Choice]] = [[] for _ in range(n)]
    first = [POSITIONS.index(dealer(b.board)) for b in boards]
    kept: dict[str, LearnerCalls] = {}

    def position(i: int) -> str:
        return POSITIONS[(first[i] + states[i].to_call) % 4]

    def add(i: int, choice: Choice) -> None:
        states[i].add(choice.call)
        choices[i].append(choice)

    def model_calls(seat: Seat, rows: list[int]) -> None:
        """One batched call for every auction in `rows`, all waiting on `seat`."""
        policy = models.policy(seat)
        positions = [position(i) for i in rows]
        hand, vul, calls, length, who, legal, hands = [], [], [], [], [], [], []
        for i, pos in zip(rows, positions, strict=True):
            b, state = boards[i], states[i]
            k = POSITIONS.index(pos)
            order = [POSITIONS[(k + j) % 4] for j in range(4)]
            auction, count = auction_vector(state.calls)
            hand.append(hand_vector(b.deal[pos]))
            vul.append(vul_vector(vulnerable(b.board, pos), vulnerable(b.board, order[1])))
            calls.append(auction)
            length.append(count)
            who.append(identities(tables[i], pos, policy.systems))
            legal.append(state.legal())
            if seat.kind == "learner":
                hands.append(hands_vector([b.deal[p] for p in order]))
        x = PlayerInputs(
            hand=np.stack(hand),
            vul=np.stack(vul),
            calls=np.stack(calls),
            length=np.array(length, dtype=np.int64),
            who=np.array(who, dtype=np.int64),
            legal=np.stack(legal),
        )
        with torch.no_grad():
            logp = torch.log_softmax(policy(x), dim=-1).cpu()
        if greedy:
            actions = logp.argmax(dim=-1)
        else:
            actions = torch.multinomial(logp.exp(), 1, generator=generator)[:, 0]
        if seat.kind == "learner":
            k = kept.setdefault(seat.name, LearnerCalls())
            k.players.append(x)
            k.critics.append(CriticInputs(np.stack(hands), x.vul, x.calls, x.length))
            k.actions.append(actions.numpy())
            k.logps.append(logp.gather(1, actions[:, None])[:, 0].numpy())
            k.deals.append(np.array(rows))
            k.north_south.append(np.array([p in "NS" for p in positions]))
        for i, a in zip(rows, actions.tolist(), strict=True):
            add(i, Choice(CALLS[a], "/".join(states[i].calls), True))

    active = list(range(n))
    while active:
        waiting: dict[Seat, list[int]] = {}
        for i in active:
            state, pos = states[i], position(i)
            seat = tables[i].seat(pos)
            if len(state.calls) >= MAX_AUCTION or seat.kind == "pass":
                add(i, Choice("P", "/".join(state.calls), True))
            elif seat.kind == "system":
                bidder = models.library.bidder(seat.name)
                add(i, bidder.choose(boards[i].deal[pos], state.calls))
            else:
                waiting.setdefault(seat, []).append(i)
        for seat, rows in waiting.items():
            model_calls(seat, rows)
        active = [i for i in active if not states[i].finished]

    biddings = []
    for i, b in enumerate(boards):
        seats = [POSITIONS[(first[i] + k) % 4] for k in range(len(choices[i]))]
        calls = tuple(Call(s, c) for s, c in zip(seats, choices[i], strict=True))
        biddings.append(
            Bidding(dealer(b.board), calls, contract_of([(c.seat, c.call) for c in calls]))
        )
    return biddings, kept


def table_bid(table: Table, models: Models):
    """Bidding at `table`, each model taking its likeliest call: a way of
    bidding for `measure`."""
    return lambda board: bid_boards([board], [table], models, greedy=True)[0][0]
