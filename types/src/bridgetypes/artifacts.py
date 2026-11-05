"""The files a compiled system is exported as, field by field.

`bids.json` is a list of `Row`s: every auction the system reaches, and what its
last call means. `graph.json` is a `Graph`: each distinct call once, as a
`GraphNode`, its children by id. The sharded format (`index.json`,
`meanings.json`, `nodes/<k>.json`) stores each distinct `Meaning` once and the
tree as indices into them.

The optional fields are left out when empty, so a reader finds only what a call
says.
"""

from __future__ import annotations

from typing import Required, TypedDict

from .calls import CallJson
from .when import When


class Details(TypedDict, total=False):
    """What a call says besides its call and its constraint."""

    denies: list[str]
    why: str
    #: What to do next, said in words: the follow-up a convention expects.
    followUp: str
    conventionId: str
    instruction: str
    #: Which call wins where a hand fits more than one; higher wins.
    priority: int


class Meaning(Details):
    """What one call means: a row without its auction."""

    call: Required[CallJson]
    when: Required[When]
    display: Required[str]
    promises: Required[list[str]]


class Row(Meaning):
    """One auction in `bids.json`, `1C/P/1H`, and what its last call means."""

    path: Required[str]


class GraphNode(Details, total=False):
    """One distinct call in `graph.json`. `call` is its path segment; `when`,
    `display` and `promises` are left out when a reader can derive them."""

    call: Required[str]
    when: When
    display: str
    promises: list[str]
    #: The ids of the calls after it.
    next: list[str]


class SystemHeader(TypedDict):
    id: str
    name: str
    summary: str


class Graph(TypedDict):
    system: SystemHeader
    roots: list[str]
    nodes: dict[str, GraphNode]


class ShardTotals(TypedDict):
    nodes: int
    leaves: int
    maxDepth: int


class ShardIndex(TypedDict):
    """`index.json` of the sharded format."""

    #: A hash of the content: a reader fetches every other file with it, so it
    #: never mixes files from two exports.
    version: str
    #: The export the files were made from.
    source: str
    roots: list[int]
    nodes: int
    shardSize: int
    stats: ShardTotals
