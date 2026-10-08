"""Boards shared out between worker processes.

Every board is made from the run's seed and its own number, so boards are
independent: a worker plays a chunk of consecutive boards with its own
`Library`, and the chunks come back in board order. Two chunks per worker are in
flight at a time, so a run of millions holds only those in memory.

A script that uses more than one worker must start from an
`if __name__ == "__main__":` block, since each worker imports it afresh.
"""

from __future__ import annotations

import os
from collections import deque
from collections.abc import Callable, Iterator
from concurrent.futures import Future, ProcessPoolExecutor
from pathlib import Path
from typing import Any

from .library import DEFAULT_OUT, Library, default_library

#: `fn(library, seed, board, *args)`, a module-level function so a worker can
#: find it by name.
type BoardFn[T] = Callable[..., T]

#: The most boards in one chunk: large enough that handing a chunk to a worker
#: costs nothing next to playing it.
MAX_CHUNK = 256

_library: Library | None = None


def _start(root: Path) -> None:
    global _library
    _library = Library(root)


def _chunk[T](fn: BoardFn[T], args: tuple[Any, ...], seed: int, first: int, n: int) -> list[T]:
    assert _library is not None
    return [fn(_library, seed, b, *args) for b in range(first, first + n)]


def boards[T](
    fn: BoardFn[T],
    args: tuple[Any, ...],
    n: int,
    seed: int,
    first: int = 1,
    library: Library | None = None,
    workers: int | None = 1,
) -> Iterator[T]:
    """`fn` on boards `first` to `first + n - 1`, in board order.

    One worker plays every board in this process; more start a pool, each
    worker opening the library at the same root.
    """
    workers = workers or os.cpu_count() or 1
    if workers == 1:
        lib = library or default_library()
        for b in range(first, first + n):
            yield fn(lib, seed, b, *args)
        return
    root = library.root if library else DEFAULT_OUT
    # Enough chunks for every worker to have several, so the last few boards
    # do not leave all but one worker idle.
    size = max(1, min(MAX_CHUNK, -(-n // (workers * 4))))
    starts = iter(range(first, first + n, size))
    pool = ProcessPoolExecutor(workers, initializer=_start, initargs=(root,))
    pending: deque[Future[list[T]]] = deque()

    def submit() -> None:
        s = next(starts, None)
        if s is not None:
            pending.append(pool.submit(_chunk, fn, args, seed, s, min(size, first + n - s)))

    try:
        for _ in range(workers * 2):
            submit()
        while pending:
            done = pending.popleft().result()
            submit()
            yield from done
    finally:
        pool.shutdown(wait=True, cancel_futures=True)
