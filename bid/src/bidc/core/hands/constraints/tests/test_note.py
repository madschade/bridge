"""`Note`: text a constraint carries for people."""

from __future__ import annotations

from bidc.core.hands.constraints.note import Note


def test_a_note_reads_quoted_and_exports_its_text():
    assert str(Note("two keycards")) == '"two keycards"'
    assert Note.when([Note("a"), Note("b")]) == {"notes": ["a", "b"]}


def test_notes_order_by_their_text():
    assert sorted([Note("b"), Note("a")]) == [Note("a"), Note("b")]
