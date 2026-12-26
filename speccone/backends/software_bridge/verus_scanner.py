"""Surface audit for explicit verus! token trees in Rust source."""

from __future__ import annotations

from pathlib import Path

from ._blocks import attribute, declarations, owners
from ._contracts import frames, guards
from ._source import MAX_BYTES, Source

_ATTRS = {
    "external_body": ("The body is outside verification. Audit the trusted contract.", True),
    "external": ("An item is excluded from verification. Check the coverage boundary.", False),
    "external_fn_specification": (
        "Review the specification supplied for an external function.",
        True,
    ),
    "exec_allows_no_decreases_clause": ("Lightweight termination checks are relaxed here.", False),
    "trusted": ("Check the scope of this no-cheating exemption.", False),
}


def _macros(s):
    t = s.words
    ranges = []
    i = 0
    while i + 2 < len(t):
        if t[i : i + 2] == ["verus", "!"] and t[i + 2] in {"{", "(", "["}:
            end = s.pairs.get(i + 2, len(t))
            ranges.append((i + 3, end))
            declarations(s, i + 3, end)
            i = end + 1
        else:
            i += 1
    if not ranges:
        s.problem(0, "no explicit verus! block, Rust contracts not inspected")
    return ranges


def _trust(s, ranges):
    t = s.words
    skip = current = 0
    for i, d in enumerate(owners(s)):
        if i < skip:
            continue
        while current < len(ranges) and i >= ranges[current][1]:
            current += 1
        inside = current < len(ranges) and ranges[current][0] <= i
        end = attribute(s, i)
        # Inner crate/module exemptions can precede verus! itself.
        if end:
            skip = end
            a = i + 2 + int(t[i + 1] == "!")
            if a + 2 >= end or t[a] not in {"verus", "verifier"} or t[a + 1] != "::":
                continue
            key = t[a + 2]
            if key in _ATTRS:
                message, block = _ATTRS[key]
                s.emit(d, 0, i, end, message, block=block, token=key)
            continue
        if not inside:
            continue
        w = t[i]
        if w in {"admit", "assume"} and t[i + 1 : i + 2] == ["("] and t[i - 1] not in {"fn", "."}:
            s.emit(d, 0, i, i + 1, "An unchecked fact enters verification.", block=True, token=w)
        elif w == "unsafe":
            s.emit(d, 0, i, i + 1, "Review the safety obligations at this Rust boundary.", token=w)
        elif (w == "axiom" and t[i + 1 : i + 2] == ["fn"]) or w == "assume_specification":
            s.emit(d, 0, i, i + 1, "Review this assumed function contract.", block=True, token=w)


def scan_source(text: str | bytes, path="input.rs", *, detect=False):
    s = Source(text, path, "verus")
    ranges = _macros(s)
    _trust(s, ranges)
    if detect and not ranges and not s.hits:
        return None
    for d in s.decls:
        guards(s, d)
        frames(s, d)
    return s.result()


def scan_file(path):
    p = Path(path)
    with p.open("rb") as f:
        return scan_source(f.read(MAX_BYTES + 1), p.name)
