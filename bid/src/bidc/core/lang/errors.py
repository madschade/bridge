"""`Loc`: where in a source file something was written. `SourceError`: a
problem with what was written there, which every layer reports the same way."""

from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True, slots=True)
class Loc:
    file: str
    line: int

    def __str__(self) -> str:
        return f"{self.file}:{self.line}"


class SourceError(Exception):
    """A diagnostic with a source location."""

    def __init__(self, loc: Loc | None, message: str, hint: str = "") -> None:
        self.loc = loc
        self.message = message
        self.hint = hint
        super().__init__(f"{loc}: {message}" if loc else message)

    def render(self) -> str:
        head = f"{self.loc}: error: {self.message}" if self.loc else f"error: {self.message}"
        return f"{head}\n  hint: {self.hint}" if self.hint else head
