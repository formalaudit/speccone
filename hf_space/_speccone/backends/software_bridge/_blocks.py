"""Shared block and contract boundaries for Dafny and Verus."""

from __future__ import annotations

from ._source import Decl, Source

_DFY_KINDS = {"method", "function", "lemma", "predicate", "class", "trait", "constructor"}
_DFY_STOPS = _DFY_KINDS | {
    "var",
    "const",
    "module",
    "type",
    "datatype",
    "newtype",
    "ghost",
    "static",
}
_CLAUSES = {
    "requires",
    "ensures",
    "reads",
    "modifies",
    "decreases",
    "recommends",
    "returns",
    "opens_invariants",
    "no_unwind",
    "invariant",
    "invariant_except_break",
    "invariant_ensures",
    "decreases_when",
    "decreases_by",
}
_MODS = {
    "ghost",
    "static",
    "opaque",
    "abstract",
    "pub",
    "open",
    "closed",
    "broadcast",
    "proof",
    "spec",
    "exec",
    "unsafe",
    "async",
    "const",
    "axiom",
    "uninterp",
}


def attribute(s, i):
    """Return the exclusive end, or None if this is not an attribute."""
    t = s.words
    if s.lang == "dafny":
        start = i if t[i : i + 2] == ["{", ":"] else None
    else:
        start = (
            i + 2
            if t[i : i + 3] == ["#", "!", "["]
            else i + 1
            if t[i : i + 2] == ["#", "["]
            else None
        )
    if start in s.pairs:
        return s.pairs[start] + 1
    return None


def _prefix(s, i, low):
    attrs = []
    w = s.words
    while i > low:
        prev = w[i - 1]
        if prev in _MODS:
            i -= 1
        elif prev in ("}", "]", ")") and i - 1 in s.pairs:
            j = s.pairs[i - 1]
            if prev == ")" and j > low and w[j - 1] == "pub":
                i = j - 1
                continue
            if prev == "]":
                j -= 1
            if j < low or attribute(s, j) != i:
                break
            attrs.append((j, i))
            i = j
        else:
            break
    return i, attrs[::-1]


def _clause(d, t, kind, a, b, s):
    if not kind:
        return
    if a < b and t[b - 1] == ",":
        b -= 1
    if a >= b:
        s.problem(s.starts[a - 1], f"empty {kind} clause")
        return
    if kind == "returns" and s.lang == "dafny":
        return
    d.clauses.append((kind, a, b))


def _header(s, d, start, limit):
    t = s.words
    key, begin = None, start
    rust = s.lang == "verus"
    for i in s.top(start, limit):
        w = t[i]
        if w == "{" and attribute(s, i):
            d.attributes.append((i, s.pairs[i] + 1))
            continue
        # A set display immediately after a frame keyword or an operator
        # belongs to the contract. The following block is the implementation.
        if w == "{" and key:
            after = s.pairs.get(i, limit) + 1
            following = t[after] if after < limit else None
            operators = {
                "==",
                "!=",
                "in",
                "!in",
                "+",
                "-",
                "*",
                "=>",
                "==>",
                "&&",
                "||",
                "else",
                "then",
            }
            if (
                not rust
                and (
                    t[i - 1] in operators
                    or i == begin
                    and (key in {"modifies", "reads", "decreases"} or following in operators)
                )
            ) or (rust and i == begin and following in {",", "{", "ensures", "requires"}):
                continue
        if w in _CLAUSES:
            _clause(d, t, key, begin, i, s)
            key, begin = w, i + 1
        elif w in {"{", ";", "}"} or (not rust and w in _DFY_STOPS) or (rust and w == "fn"):
            _clause(d, t, key, begin, i, s)
            d.header_end = i
            if w == "{":
                d.body = i
                d.end = min(s.pairs.get(i, limit - 1) + 1, limit)
            else:
                d.end = i + (w == ";")
            return
    _clause(d, t, key, begin, limit, s)
    d.header_end = d.end = limit


def _loops(s, d):
    if d.body is None or d.kind in ("class", "trait"):
        return
    t = s.words
    for i in range(d.body + 1, d.end - 1):
        if t[i] not in ("invariant", "invariant_except_break", "invariant_ensures"):
            continue
        a = i + 1
        b = next((j for j in s.top(a, d.end) if t[j] in _CLAUSES | {"{", "}", ";"}), d.end)
        _clause(d, t, "invariant", a, b, s)


def declarations(s: Source, low, limit):
    t = s.words
    rust = s.lang == "verus"
    i = low
    while i < limit:
        ae = attribute(s, i)
        if ae:
            i = ae
            continue
        w = t[i]
        field = not rust and w in ("var", "const") and i > low and t[i - 1] == "ghost"
        if not (field or (w == "fn" if rust else w in _DFY_KINDS)):
            i += 1
            continue
        start, attrs = _prefix(s, i, low)
        j = i + 1
        kind = w
        if rust and i > low and t[i - 1] in {"spec", "exec", "proof", "axiom"}:
            kind = t[i - 1] + " fn"
        if not rust and w in {"function", "predicate"} and t[j : j + 1] == ["method"]:
            j += 1
        while j < limit and (ae := attribute(s, j)):
            attrs.append((j, ae))
            j = ae
        if w == "constructor" and t[j : j + 1] == ["("]:
            j = i
        identifier = t[j] if j < limit else ""
        if rust and identifier.startswith("r#"):
            identifier = identifier[2:]
        if not identifier.replace("'", "_").isidentifier():
            s.problem(s.starts[i], "unrecognized declaration name")
            i += 1
            continue
        ghost = "ghost" in t[start:i] or kind in {"lemma", "proof fn", "spec fn"}
        d = Decl(t[j], kind, start, j, j + 1, j + 1, ghost=ghost, attributes=attrs)
        _header(s, d, j + 1, limit)
        _loops(s, d)
        s.decls.append(d)
        # Enter class/trait bodies. Skip executable code, including local ghost variables.
        i = d.header_end + 1 if d.body is not None and w in {"class", "trait"} else d.end


def owners(s):
    """Map tokens to the innermost declaration without a per-token linear search."""
    active = []
    it = iter(s.decls)
    upcoming = next(it, None)
    for i in range(len(s.words)):
        while upcoming and upcoming.start <= i:
            active.append(upcoming)
            upcoming = next(it, None)
        while active and i >= active[-1].end:
            active.pop()
        yield active[-1] if active else None
