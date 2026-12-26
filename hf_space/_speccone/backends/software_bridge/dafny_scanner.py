"""Dafny source audit. Reads no includes and never executes project code."""

from __future__ import annotations

from pathlib import Path

from ._blocks import attribute, declarations, owners
from ._contracts import frames, guards
from ._source import MAX_BYTES, Source

_ATTRS = {
    "axiom": ("The declaration or statement carries an axiom attribute.", True),
    "assume": ("Review this explicit assumption attribute and its toolchain semantics.", True),
    "verify": ("Verification has been disabled for this declaration.", True),
    "extern": ("Check the external implementation and independently audit its contract.", False),
}


def _proved_first(s, i):
    """Only recognize an immediately preceding, literally identical assert."""
    t = s.words
    if not i or t[i - 1] != ";":
        return False
    a = i - 2
    while a >= 0 and t[a] not in {";", "{", "}"}:
        a -= 1
    if t[a + 1] != "assert":
        return False
    end = next((j for j in s.top(i + 1, len(t)) if t[j] in {";", ",", "}"}), len(t))
    return t[a + 2 : i - 1] == t[i + 1 : end]


def _trust(s):
    t = s.words
    skip = 0
    for i, d in enumerate(owners(s)):
        if i < skip:
            continue
        end = attribute(s, i)
        if end:
            skip = end
            key = t[i + 2] if i + 2 < end else ""
            if key not in _ATTRS or key == "verify" and t[i + 3 : end - 1] != ["false"]:
                continue
            if key == "extern" and d and d.body is not None and d.parts("ensures"):
                continue
            message, block = _ATTRS[key]
            s.emit(d, 0, i, end, message, block=block, token=key)
        elif t[i] == "assume":
            # In 'assume {:axiom} P' this is one trust site, not two.
            end = attribute(s, i + 1)
            skip = end or i + 1
            s.emit(
                d, 0, i, skip, "An assumption is available without a proof.", block=True, token=t[i]
            )
        elif t[i] == "expect" and not _proved_first(s, i):
            s.emit(
                d,
                0,
                i,
                i + 1,
                "Runtime check assumed during verification. Look for an independent proof first.",
                token=t[i],
            )


def _ghost(s):
    t = s.words
    ghost_names = {d.name for d in s.decls if d.ghost}
    used = set()
    for d in s.decls:
        if d.kind in ("class", "trait") or d.ghost:
            continue
        used.update(t[d.start : d.end])
        output = set()
        ghosts = ghost_names | {
            t[i + 1] for i in range(d.ident + 1, d.header_end - 1) if t[i] == "ghost"
        }
        for i in s.top(d.ident + 1, d.header_end):
            if t[i : i + 2] == ["returns", "("] and i + 1 in s.pairs:
                output.update(t[j] for j in range(i + 2, s.pairs[i + 1]) if t[j + 1] == ":")
        posts = d.parts("ensures")
        ids = {w for a, b in posts for w in t[a:b] if w.isidentifier()}
        if output - ghosts and ids & ghosts and not ids & (output - ghosts):
            s.emit(
                d,
                4,
                *posts[0],
                "Postconditions refer to ghost state without mentioning the result.",
                operation="unlinked result",
                ghost_names=sorted(ids & ghosts),
            )
    for d in s.decls:
        if (
            d.ghost
            and d.kind in {"method", "predicate", "function"}
            and d.name not in used
            and (
                d.kind == "method"
                or not used
                or d.body is not None
                and t[d.body + 1 : d.end - 1] == ["true"]
            )
        ):
            s.emit(
                d,
                4,
                d.ident,
                d.ident + 1,
                "No local executable reference to this ghost specification was found.",
                operation="isolated ghost specification",
            )


def scan_source(text: str | bytes, path="input.dfy"):
    s = Source(text, path, "dafny")
    declarations(s, 0, len(s.words))
    _trust(s)
    for d in s.decls:
        guards(s, d)
        frames(s, d)
    _ghost(s)
    return s.result()


def scan_file(path):
    p = Path(path)
    with p.open("rb") as f:
        return scan_source(f.read(MAX_BYTES + 1), p.name)
