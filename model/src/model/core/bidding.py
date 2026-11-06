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
from bridgesim.core.hand import Bidding, Call
from bridgesim.core.library import Library
from bridgetypes.board import dealer, vulnerable
from bridgetypes.calls import PASS, parse_call
from bridgetypes.seats import Seat, Side
from deals.core.corpus import Board

from .auction import AuctionState
from .encode import CALLS, auction_vector, hand_vector, hands_vector, vul_vector
from .nets import CriticInputs, PlayerInputs, Policy
from .seats import Caller, Table, identities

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

    def policy(self, caller: Caller) -> Policy:
        if caller.kind == "learner":
            return self.learners[caller.name]
        if caller.name not in self._frozen:
            path = frozen_path(caller.name, self.runs)
            if not path.is_file():
                raise FileNotFoundError(f"no saved model at {path}")
            self._frozen[caller.name] = Policy.load(path)
        return self._frozen[caller.name]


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
    first = [dealer(b.board) for b in boards]
    kept: dict[str, LearnerCalls] = {}

    def position(i: int) -> Seat:
        return first[i].after(states[i].to_call)

    def add(i: int, choice: Choice) -> None:
        states[i].add(choice.call.segment)
        choices[i].append(choice)

    def model_calls(caller: Caller, rows: list[int]) -> None:
        """One batched call for every auction in `rows`, all waiting on `caller`."""
        policy = models.policy(caller)
        positions = [position(i) for i in rows]
        hand, vul, calls, length, who, legal, hands = [], [], [], [], [], [], []
        for i, pos in zip(rows, positions, strict=True):
            b, state = boards[i], states[i]
            order = [pos.after(j) for j in range(len(Seat))]
            auction, count = auction_vector(state.calls)
            hand.append(hand_vector(b.deal[pos]))
            vul.append(vul_vector(vulnerable(b.board, pos), vulnerable(b.board, order[1])))
            calls.append(auction)
            length.append(count)
            who.append(identities(tables[i], pos, policy.systems))
            legal.append(state.legal())
            if caller.kind == "learner":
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
        if caller.kind == "learner":
            k = kept.setdefault(caller.name, LearnerCalls())
            k.players.append(x)
            k.critics.append(CriticInputs(np.stack(hands), x.vul, x.calls, x.length))
            k.actions.append(actions.numpy())
            k.logps.append(logp.gather(1, actions[:, None])[:, 0].numpy())
            k.deals.append(np.array(rows))
            k.north_south.append(np.array([p.side is Side.NS for p in positions]))
        for i, a in zip(rows, actions.tolist(), strict=True):
            add(i, Choice(parse_call(CALLS[a]), "/".join(states[i].calls), True))

    active = list(range(n))
    while active:
        waiting: dict[Caller, list[int]] = {}
        for i in active:
            state, pos = states[i], position(i)
            caller = tables[i].caller(pos)
            if len(state.calls) >= MAX_AUCTION or caller.kind == "pass":
                add(i, Choice(PASS, "/".join(state.calls), True))
            elif caller.kind == "system":
                bidder = models.library.bidder(caller.name)
                auction = [parse_call(c) for c in state.calls]
                add(i, bidder.choose(boards[i].deal[pos], auction))
            else:
                waiting.setdefault(caller, []).append(i)
        for caller, rows in waiting.items():
            model_calls(caller, rows)
        active = [i for i in active if not states[i].finished]

    biddings = []
    for i in range(len(boards)):
        seats = [first[i].after(k) for k in range(len(choices[i]))]
        calls = tuple(Call(s, c) for s, c in zip(seats, choices[i], strict=True))
        biddings.append(Bidding(first[i], calls))
    return biddings, kept


def table_bid(table: Table, models: Models):
    """Bidding at `table`, each model taking its likeliest call: a way of
    bidding for `measure`."""
    return lambda board: bid_boards([board], [table], models, greedy=True)[0][0]
