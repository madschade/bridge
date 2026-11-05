"""`Note`: text a constraint carries for people."""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass

from bridgetypes.when import When


@dataclass(frozen=True, slots=True, order=True)
class Note:
    """Text for people. It bounds nothing: every hand holds it."""

    text: str

    @staticmethod
    def when(held: Sequence[Note]) -> When:
        return When(notes=[n.text for n in held])

    @staticmethod
    def read(when: When) -> tuple[Note, ...]:
        return tuple(Note(text) for text in when.get("notes", []))

    def __str__(self) -> str:
        return f'"{self.text}"'
