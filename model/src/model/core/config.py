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
from dataclasses import dataclass, fields, replace
from pathlib import Path
from typing import cast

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
    def parse(cls, raw: dict[str, object], default_name: str) -> RunConfig:
        """The config a parsed TOML file holds; a setting unknown or of the
        wrong type is a `ValueError` naming it."""
        _known(raw, {"name", "start", "data", "train", "table"}, "the config")
        data_raw = _table(raw.get("data", {}), "[data]")
        _known(data_raw, {f.name for f in fields(Data)}, "[data]")
        default = Data()
        data = Data(
            Path(_typed(data_raw.get("corpus", str(default.corpus)), str, "[data] corpus")),
            _typed(data_raw.get("seed", default.seed), int, "[data] seed"),
            _span(data_raw.get("train", default.train), "train"),
            _span(data_raw.get("holdout", default.holdout), "holdout"),
        )
        training = _training(_table(raw.get("train", {}), "[train]"))
        if training.reward not in ("par", "best"):
            raise ValueError(f"[train] reward is par or best, given {training.reward!r}")
        tables_raw = raw.get("table", [])
        if not isinstance(tables_raw, list):
            raise ValueError("[[table]] is a list of tables")
        tables = []
        for item in cast(list[object], tables_raw):
            t = _table(item, "a [[table]]")
            _known(t, {"weight", *Seat}, "a [[table]]")
            missing = [s for s in Seat if s not in t]
            if missing:
                raise ValueError(f"a [[table]] has no seat for {', '.join(missing)}")
            n, e, s, w = (_typed(t[seat], str, f"a [[table]]'s {seat}") for seat in Seat)
            weight = _typed(t.get("weight", 1), (int, float), "a [[table]]'s weight")
            tables.append(Table.parse(n, e, s, w, float(weight)))
        start_raw = _table(raw.get("start", {}), "[start]")
        start = {k: _typed(v, str, f"[start] {k}") for k, v in start_raw.items()}
        name = _typed(raw.get("name", default_name), str, "name")
        config = cls(name, data, training, tuple(tables), start)
        if not config.learners:
            raise ValueError("no table has a learner: nothing to train")
        strangers = set(start) - set(config.learners)
        if strangers:
            raise ValueError(f"[start] names learners no table has: {', '.join(sorted(strangers))}")
        return config


def _known(raw: dict[str, object], keys: set[str], where: str) -> None:
    unknown = set(raw) - keys
    if unknown:
        raise ValueError(f"{where} has unknown settings: {', '.join(sorted(unknown))}")


def _table(value: object, where: str) -> dict[str, object]:
    """A TOML table: its keys are strings."""
    if not isinstance(value, dict):
        raise ValueError(f"{where} is a table of settings, given {value!r}")
    return cast(dict[str, object], value)


def _typed[T](value: object, kind: type[T] | tuple[type[T], ...], where: str) -> T:
    """`value`, checked to be a `kind`; TOML's `true` is not a number here."""
    if not isinstance(value, kind) or (isinstance(value, bool) and kind is not bool):
        raise ValueError(f"{where} has the wrong type: {value!r}")
    return value


def _training(raw: dict[str, object]) -> Training:
    """`[train]`: each setting the type of its default, an int allowed for a float."""
    _known(raw, {f.name for f in fields(Training)}, "[train]")
    default = Training()
    values: dict[str, object] = {}
    for name, value in raw.items():
        kind = type(getattr(default, name))
        if kind is float:
            values[name] = float(_typed(value, (int, float), f"[train] {name}"))
        else:
            values[name] = _typed(value, kind, f"[train] {name}")
    return replace(default, **values)  # type: ignore[arg-type]


def _span(value: object, name: str) -> tuple[int, int]:
    """A `[first, last]` pair of board numbers, as TOML gives it."""
    match value:
        case [int(first), int(last)] | (int(first), int(last)):
            return first, last
    raise ValueError(f"[data] {name} is [first, last], given {value!r}")
