"""`Invocation`: a block or ladder named with its arguments, `raise(T=H)`."""

from __future__ import annotations

from dataclasses import dataclass, field

from .errors import Loc, SourceError
from .subst import subst


@dataclass(slots=True)
class Invocation:
    """A reference to a block or ladder with bound arguments.

    Arguments may be positional or named: `weak-two(S)` and `weak-two(T=S)` are
    the same call. Positional is the readable form for a one-parameter ladder,
    named for anything wider.
    """

    name: str
    args: dict[str, str] = field(default_factory=dict)
    positional: list[str] = field(default_factory=list)
    loc: Loc | None = None

    def substitute(self, bindings: dict[str, str]) -> Invocation:
        return Invocation(
            self.name,
            {k: subst(v, bindings) for k, v in self.args.items()},
            [subst(v, bindings) for v in self.positional],
            self.loc,
        )

    def resolve(self, params: list[str], loc: Loc | None) -> dict[str, str]:
        """Bind positional arguments onto `params`, then merge the named ones."""
        if len(self.positional) > len(params):
            raise SourceError(
                loc or self.loc,
                f"{self.name!r} takes {len(params)} argument(s), "
                f"given {len(self.positional)} positionally",
            )
        out = dict(zip(params, self.positional, strict=False))
        for k, v in self.args.items():
            if k in out:
                raise SourceError(loc or self.loc, f"{self.name!r} got {k!r} twice")
            out[k] = v
        return out

    def key(self) -> tuple:
        return (self.name, tuple(self.positional), tuple(sorted(self.args.items())))

    def __str__(self) -> str:
        inner = ", ".join(self.positional + [f"{k}={v}" for k, v in self.args.items()])
        return f"{self.name}({inner})"


def parse_signature(text: str, loc: Loc) -> tuple[str, list[str]]:
    """`major-raise(M, step)` -> ("major-raise", ["M", "step"])."""
    text = text.strip()
    if "(" not in text:
        return text, []
    name, _, tail = text.partition("(")
    if not tail.endswith(")"):
        raise SourceError(loc, f"missing ')' in signature {text!r}")
    params = [p.strip() for p in tail[:-1].split(",") if p.strip()]
    return name.strip(), params


def parse_invocation(text: str, loc: Loc) -> Invocation:
    """`raise-structure(M=H, step=2)` -> Invocation."""
    name, given = parse_signature(text, loc)
    args: dict[str, str] = {}
    positional: list[str] = []
    for g in given:
        if "=" in g:
            k, _, v = g.partition("=")
            args[k.strip()] = v.strip()
        elif args:
            raise SourceError(
                loc,
                f"positional argument {g!r} after a named one",
                "put positional arguments first, e.g. major-raise(H, step=2)",
            )
        else:
            positional.append(g.strip())
    return Invocation(name, args, positional, loc)
