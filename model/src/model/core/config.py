"""A training run's config: which deals, how to train, and the tables played.

name = "first-run"          # the run's folder under model/out/runs/; the file's name by default

[start]                     # optional: learners that start from saved weights
a = "constructive/a/latest"

[data]
train = [1, 90000]          # boards trained on
holdout = [90001, 100000]   # boards only measured on

[train]
rounds = 2000               # see `Training` for every setting
deals = 512

[[table]]                   # one or more; a deal goes to a table in proportion to its weight
weight = 2
N = "learner:a"
E = "system:sayc"
S = "learner:a"
W = "system:sayc"
"""

from __future__ import annotations

import tomllib
from dataclasses import dataclass, fields
from pathlib import Path
from typing import Any

from bridgetypes.seats import Seat
from deals.core.corpus import DEFAULT_PATH

from .seats import Table


@dataclass(frozen=True, slots=True)
class Data:
    corpus: Path = DEFAULT_PATH
    seed: int = 1
    #: First and last board, both included.
    train: tuple[int, int] = (1, 90000)
    holdout: tuple[int, int] = (90001, 100000)


@dataclass(frozen=True, slots=True)
class Training:
    #: Rounds to train; each bids `deals` training deals and updates every learner.
    rounds: int = 2000
    deals: int = 512
    #: What each side's IMPs are counted against: `par`, the deal's par
    #: score; or `best`, the most the side can score in a contract of its
    #: own, which suits tables where the opponents only pass, since par counts
    #: what the opponents could have made and a side that passes is credited
    #: with it.
    reward: str = "par"
    #: The learning rate of both networks.
    lr: float = 3e-4
    #: How much the policy is rewarded for keeping its choices open.
    entropy: float = 0.1
    #: How far one update may move a call's probability, as a ratio from 1.
    clip: float = 0.2
    #: Passes over each round's calls, in minibatches of `minibatch` calls.
    epochs: int = 4
    minibatch: int = 1024
    #: Rounds between saved copies of the weights, and between measurements on
    #: the first `eval_deals` held-out deals.
    save_every: int = 50
    eval_every: int = 50
    eval_deals: int = 2000
    #: The width of both networks.
    hidden: int = 256
    seed: int = 1


@dataclass(frozen=True, slots=True)
class RunConfig:
    name: str
    data: Data
    training: Training
    tables: tuple[Table, ...]
    #: Learners that start from saved weights, named as `frozen:` seats name
    #: them; the rest start untrained.
    start: dict[str, str]

    @property
    def learners(self) -> tuple[str, ...]:
        return tuple(
            sorted({s.name for t in self.tables for s in t.callers if s.kind == "learner"})
        )

    @property
    def systems(self) -> tuple[str, ...]:
        """The systems the tables name, which the learners know by name."""
        return tuple(sorted({s.name for t in self.tables for s in t.callers if s.kind == "system"}))

    @classmethod
    def load(cls, path: Path) -> RunConfig:
        return cls.parse(tomllib.loads(path.read_text()), path.stem)

    @classmethod
    def parse(cls, raw: dict[str, Any], default_name: str) -> RunConfig:
        _known(raw, {"name", "start", "data", "train", "table"}, "the config")
        data = _section(Data, raw.get("data", {}), "[data]")
        data = Data(
            Path(data.corpus),
            data.seed,
            _span(data.train, "train"),
            _span(data.holdout, "holdout"),
        )
        training = _section(Training, raw.get("train", {}), "[train]")
        if training.reward not in ("par", "best"):
            raise ValueError(f"[train] reward is par or best, given {training.reward!r}")
        tables = []
        for t in raw.get("table", []):
            _known(t, {"weight", *Seat}, "a [[table]]")
            missing = [s for s in Seat if s not in t]
            if missing:
                raise ValueError(f"a [[table]] has no seat for {', '.join(missing)}")
            n, e, s, w = (t[seat] for seat in Seat)
            tables.append(Table.parse(n, e, s, w, float(t.get("weight", 1))))
        start = {str(k): str(v) for k, v in raw.get("start", {}).items()}
        config = cls(raw.get("name", default_name), data, training, tuple(tables), start)
        if not config.learners:
            raise ValueError("no table has a learner: nothing to train")
        strangers = set(start) - set(config.learners)
        if strangers:
            raise ValueError(f"[start] names learners no table has: {', '.join(sorted(strangers))}")
        return config


def _known(raw: dict[str, Any], keys: set[str], where: str) -> None:
    unknown = set(raw) - keys
    if unknown:
        raise ValueError(f"{where} has unknown settings: {', '.join(sorted(unknown))}")


def _section[T](cls: type[T], raw: dict[str, Any], where: str) -> T:
    _known(raw, {f.name for f in fields(cls)}, where)  # type: ignore[arg-type]
    return cls(**raw)


def _span(value: object, name: str) -> tuple[int, int]:
    """A `[first, last]` pair of board numbers, as TOML gives it."""
    match value:
        case [int(first), int(last)] | (int(first), int(last)):
            return first, last
    raise ValueError(f"[data] {name} is [first, last], given {value!r}")
