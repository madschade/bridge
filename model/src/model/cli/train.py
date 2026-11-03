"""`model train`: train the learners of a run config."""

from __future__ import annotations

from bridgesim.core.library import Library
from model.core.config import RunConfig
from model.core.train import train


def cmd_train(args) -> int:
    config = RunConfig.load(args.config)
    run = train(
        config,
        args.config.read_text(),
        Library(args.out),
        args.resume,
        say=lambda text: print(text, flush=True),
    )
    print(f"done: {run}")
    return 0
