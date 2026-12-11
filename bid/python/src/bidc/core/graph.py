"""`Graph`: the compiled system. Its nodes (`OutNode`), keyed by id, the
openings' ids, and what the compiler reported (`Diagnostic`)."""

from __future__ import annotations

import hashlib
from dataclasses import dataclass, field
from enum import StrEnum
from typing import NamedTuple

from bidc.core.hands.constraints.constraint import Constraint
from bidc.core.lang.errors import Loc
from bridgetypes.calls import Call

from .state import State


class Level(StrEnum):
    """How bad a diagnostic is."""

    ERROR = "error"
    WARNING = "warning"
    INFO = "info"


@dataclass(slots=True)
class Diagnostic:
    """One thing the compiler reports: where, how bad, and what to do."""

    level: Level
    message: str
    loc: Loc | None = None
    path: str = ""
    hint: str = ""

    def render(self) -> str:
        head = f"{self.loc}: " if self.loc else ""
        out = f"{head}{self.level}: {self.message}"
        if self.path:
            out += f"\n     at: {self.path}"
        if self.hint:
            out += f"\n   hint: {self.hint}"
        return out


class Speaker(StrEnum):
    """Which side makes a node's call: the dealer's, or the other."""

    SYSTEM = "system"
    OPPONENT = "opponent"


class Counts(NamedTuple):
    """Nodes by `Speaker`."""

    system: int
    opponent: int


@dataclass(slots=True)
class OutNode:
    """One node: a call at one position. `children` are node ids."""

    id: str
    call: Call
    when: Constraint
    display: str
    promises: list[str] = field(default_factory=list)
    denies: list[str] = field(default_factory=list)
    why: str = ""
    follow_up: str = ""
    convention: str = ""
    instruction: str = ""
    priority: int | None = None
    kind: Speaker = Speaker.SYSTEM
    children: list[str] = field(default_factory=list)
    #: The first path the node was compiled on, for diagnostics.
    sample_path: str = ""
    #: The rule it came from, and the situation that chose that rule's set. For
    #: `explain`; not exported.
    rule_loc: str = ""
    situation_loc: str = ""


@dataclass(slots=True)
class Graph:
    """The nodes, the openings, and the diagnostics."""

    nodes: dict[str, OutNode] = field(default_factory=dict)
    roots: list[str] = field(default_factory=list)
    diagnostics: list[Diagnostic] = field(default_factory=list)
    #: How many times a position's subtree was shared instead of compiled.
    reused: int = 0

    def add(self, node: OutNode) -> str:
        self.nodes[node.id] = node
        return node.id

    @property
    def errors(self) -> list[Diagnostic]:
        return [d for d in self.diagnostics if d.level is Level.ERROR]

    @property
    def warnings(self) -> list[Diagnostic]:
        return [d for d in self.diagnostics if d.level is Level.WARNING]

    @property
    def infos(self) -> list[Diagnostic]:
        return [d for d in self.diagnostics if d.level is Level.INFO]

    def counts(self) -> Counts:
        system = sum(1 for n in self.nodes.values() if n.kind is Speaker.SYSTEM)
        return Counts(system, len(self.nodes) - system)


def position_id(st: State) -> str:
    """A position's id: a hash of its sharing key."""
    return hashlib.blake2b(repr(st.key()).encode(), digest_size=8).hexdigest()


def node_id(st: State, call: Call) -> str:
    """A node's id: a hash of its position's sharing key and its call. The same
    in every process and every run."""
    raw = repr((st.key(), call.segment)).encode()
    return hashlib.blake2b(raw, digest_size=8).hexdigest()
