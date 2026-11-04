"""`bridgetypes` — the vocabulary of bridge as types, shared by every package.

Each type is a `StrEnum` whose values are the one-letter spellings the files
and logs already use (`S`, `N`), so a member is equal to its letter, hashes
like it, and serialises as it: typing a value changes no output.
"""
