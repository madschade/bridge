"""The two networks a learner trains.

The policy chooses calls. It reads only what a player at the table knows: their
own hand, the vulnerability, the auction, and who sits in the other seats.

The critic grades calls while training. It also reads all four hands, so it
can judge how much a deal was worth before anyone bid; it never chooses a call
and is not kept for bidding.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from pathlib import Path

import numpy as np
import torch
from torch import nn

from .auction import FIRST_BID
from .encode import CALLS
from .seats import NAMED_SYSTEM

#: Systems a model can be told of by name.
MAX_SYSTEMS = 8

#: Every policy's logits start from a lean towards cheap calls, which training
#: can override: pass weighs `PASS_WEIGHT` and a double or redouble
#: `DOUBLE_WEIGHT`; each bid at the level of the cheapest legal bid weighs 1,
#: and each level above that weighs `JUMP_COST` times less again. Without it
#: an untrained partner jumps at random to the six level as readily as it
#: raises, so passing beats any bid before partner can learn what a bid means.
PASS_WEIGHT = 8.0
DOUBLE_WEIGHT = 0.2
JUMP_COST = 6.0


@dataclass(frozen=True, slots=True)
class PlayerInputs:
    """What players at the table know, one row each."""

    #: Their hand, (N, 52).
    hand: np.ndarray
    #: Whether their side and the opponents are vulnerable, (N, 2).
    vul: np.ndarray
    #: The auction so far, (N, MAX_CALLS), and how many calls it has, (N,).
    calls: np.ndarray
    length: np.ndarray
    #: Who partner, the left-hand and the right-hand opponent are, (N, 3).
    who: np.ndarray
    #: Which calls are legal, (N, len(CALLS)).
    legal: np.ndarray


@dataclass(frozen=True, slots=True)
class CriticInputs:
    """What the critic knows: every hand, the player's first, then the
    left-hand opponent's, partner's and the right-hand opponent's, (N, 208)."""

    hands: np.ndarray
    vul: np.ndarray
    calls: np.ndarray
    length: np.ndarray


class AuctionReader(nn.Module):
    """The auction, call by call, each call known with who made it: 0 the
    player, 1 the right-hand opponent, 2 partner, 3 the left-hand opponent."""

    def __init__(self, hidden: int, embed: int) -> None:
        super().__init__()
        self.call = nn.Embedding(len(CALLS) + 1, embed, padding_idx=0)
        self.seat = nn.Embedding(4, embed)
        self.gru = nn.GRU(embed, hidden, batch_first=True)

    def forward(self, calls: torch.Tensor, length: torch.Tensor) -> torch.Tensor:
        steps = torch.arange(calls.shape[1], device=calls.device)
        seat = (length[:, None] - steps[None, :]) % 4
        x = self.call(calls) + self.seat(seat) * (calls > 0)[..., None]
        out, _ = self.gru(x)
        last = out[torch.arange(len(length), device=out.device), (length - 1).clamp(min=0)]
        return last * (length > 0)[:, None]


def _mlp(inputs: int, hidden: int, outputs: int) -> nn.Sequential:
    return nn.Sequential(
        nn.Linear(inputs, hidden),
        nn.ReLU(),
        nn.Linear(hidden, hidden),
        nn.ReLU(),
        nn.Linear(hidden, outputs),
    )


class Policy(nn.Module):
    def __init__(self, systems: tuple[str, ...] = (), hidden: int = 256, embed: int = 32) -> None:
        super().__init__()
        if len(systems) > MAX_SYSTEMS:
            raise ValueError(f"a model can know at most {MAX_SYSTEMS} systems by name")
        #: The systems this model knows by name, in the order it numbers them.
        self.systems = systems
        self.hidden, self.embed = hidden, embed
        self.auction = AuctionReader(hidden, embed)
        self.who = nn.Embedding(NAMED_SYSTEM + MAX_SYSTEMS, 16)
        self.head = _mlp(52 + 2 + 3 * 16 + hidden, hidden, len(CALLS))
        # The network starts out adding nothing to the lean.
        last = self.head[-1]
        assert isinstance(last, nn.Linear)
        nn.init.zeros_(last.weight)
        nn.init.zeros_(last.bias)

    def forward(self, x: PlayerInputs) -> torch.Tensor:
        """Logits for every call, (N, len(CALLS)); illegal calls far below the rest."""
        device = next(self.parameters()).device
        hand = torch.from_numpy(x.hand).float().to(device)
        vul = torch.from_numpy(x.vul).float().to(device)
        calls = torch.from_numpy(x.calls).long().to(device)
        length = torch.from_numpy(x.length).long().to(device)
        who = torch.from_numpy(x.who).long().to(device)
        legal = torch.from_numpy(x.legal).bool().to(device)
        h = torch.cat([hand, vul, self.who(who).flatten(1), self.auction(calls, length)], dim=1)
        return (self.head(h) + lean(legal)).masked_fill(~legal, -1e9)

    def save(self, path: Path) -> None:
        path.parent.mkdir(parents=True, exist_ok=True)
        torch.save(
            {
                "systems": self.systems,
                "hidden": self.hidden,
                "embed": self.embed,
                "state": self.state_dict(),
            },
            path,
        )

    @classmethod
    def load(cls, path: Path) -> Policy:
        saved = torch.load(path, map_location="cpu")
        policy = cls(tuple(saved["systems"]), saved["hidden"], saved["embed"])
        policy.load_state_dict(saved["state"])
        return policy.eval()


def lean(legal: torch.Tensor) -> torch.Tensor:
    """The logits every policy starts from, given which calls are legal."""
    bids = legal[:, FIRST_BID:]
    cheapest = bids.float().argmax(dim=1, keepdim=True)
    rank = torch.arange(bids.shape[1], device=legal.device)[None, :]
    levels = (rank // 5 - cheapest // 5).clamp(min=0)
    return torch.cat(
        [
            torch.full_like(cheapest, math.log(PASS_WEIGHT), dtype=torch.float),
            torch.full((len(legal), FIRST_BID - 1), math.log(DOUBLE_WEIGHT), device=legal.device),
            -levels.float() * math.log(JUMP_COST),
        ],
        dim=1,
    )


class Critic(nn.Module):
    def __init__(self, hidden: int = 256, embed: int = 32) -> None:
        super().__init__()
        self.auction = AuctionReader(hidden, embed)
        self.head = _mlp(4 * 52 + 2 + hidden, hidden, 1)

    def forward(self, x: CriticInputs) -> torch.Tensor:
        """The side's expected reward, (N,)."""
        device = next(self.parameters()).device
        hands = torch.from_numpy(x.hands).float().to(device)
        vul = torch.from_numpy(x.vul).float().to(device)
        calls = torch.from_numpy(x.calls).long().to(device)
        length = torch.from_numpy(x.length).long().to(device)
        return self.head(torch.cat([hands, vul, self.auction(calls, length)], dim=1))[:, 0]
