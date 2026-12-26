"""Minimal standalone Lean source adapter. No elaboration, imports or tactic execution."""

from __future__ import annotations

from pathlib import Path

from ._blocks import owners
from ._contracts import frames, guards
from ._source import MAX_BYTES, Decl, Source

_KINDS = {"theorem", "lemma", "axiom", "def", "abbrev", "opaque", "structure"}
_COMMANDS = _KINDS | {
    "namespace",
    "end",
    "section",
    "variable",
    "import",
    "open",
    "instance",
    "inductive",
    "class",
    "example",
    "set_option",
    "notation",
    "syntax",
    "macro",
    "#",
}
_MODS = {"private", "public", "protected", "noncomputable", "unsafe", "partial", "local"}
_HARD = {"axiom", "sorry", "sorryAx", "admit"}


def _starts(s):
    """Index command lines, allowing modifiers and inline @[attributes]."""
    t = s.words
    seen = 0
    for i in s.top(0, len(t)):
        line, _ = s.pos(s.starts[i])
        if line == seen:
            continue
        seen = line
        j = i
        while t[j : j + 2] == ["@", "["] and j + 1 in s.pairs:
            j = s.pairs[j + 1] + 1
        while j < len(t) and t[j] in _MODS:
            j += 1
        if j < len(t) and t[j] in _COMMANDS and s.pos(s.starts[j])[0] == line:
            yield i, j


def _read(s):
    t = s.words
    starts = list(_starts(s))
    fields, binders = {}, {}
    for idx, (a, k) in enumerate(starts):
        b = starts[idx + 1][0] if idx + 1 < len(starts) else len(t)
        kind = t[k]
        if kind not in _KINDS:
            continue
        if k + 1 >= b:
            s.problem(s.starts[k], "missing declaration name")
            continue
        ident = k + 1
        end = ident + 1
        while end + 1 < b and t[end] == ".":
            end += 2
        name = "".join(t[ident:end])
        top = list(s.top(end, b))
        body = next(
            (
                i
                for i in top
                if t[i] in {":=", "where"}
                or (t[i] == "|" and i > end and s.pos(s.starts[i])[0] > s.pos(s.ends[i - 1])[0])
            ),
            None,
        )
        h = body if body is not None else b
        d = Decl(name, kind, a, ident, h, b, body)
        s.decls.append(d)
        if kind == "structure" and body is not None:
            record = {}
            for i in s.top(body + 1, b):
                if i + 2 < b and t[i + 1] == ":" and t[i].isidentifier():
                    record[t[i]] = i + 2
            fields[name] = record
            continue
        if kind not in {"theorem", "lemma", "axiom"}:
            continue
        colon = next((i for i in top if t[i] == ":" and i < h), h)
        local = {}
        for i in top:
            if i >= colon or t[i] not in {"(", "{", "["} or i not in s.pairs:
                continue
            j = s.pairs[i]
            sep = next((x for x in s.top(i + 1, j) if t[x] == ":"), j)
            if sep + 1 < j:
                for v in t[i + 1 : sep]:
                    local[v] = t[sep + 1]
                # Binder types are candidates, never inferred propositions.
                relation = any(
                    x in {"=", "≠", "<", ">", "≤", "≥", "∧", "∨", "¬", "↔", "→"}
                    for x in t[sep + 1 : j]
                )
                proof_name = any(x.startswith(("h", "proof", "cert")) for x in t[i + 1 : sep])
                if (
                    relation
                    or proof_name
                    and sep + 2 < j
                    or t[sep + 1] in {"False", "True"}
                    or local.get(t[sep + 1]) == "Prop"
                ):
                    d.clauses.append(("requires", sep + 1, j))
        binders[a] = local
        begin = colon + 1
        for i in top:
            if begin < i < h and t[i] in {"→", "->"}:
                d.clauses.append(("requires", begin, i))
                begin = i + 1
        if begin < h:
            d.clauses.append(("ensures", begin, h))
        else:
            s.problem(s.starts[k], "could not isolate theorem conclusion")
    return fields, binders


def _projection(s, d, fields, local):
    """Flag a direct proof projection, with its actual local field as related evidence."""
    if d.body is None or not d.parts("ensures"):
        return
    t = s.words
    start = d.body + 1
    while start < d.end and t[start] in {"by", "exact", "apply"}:
        start += 1
    a, b = s.unwrap(start, d.end)
    if b - a != 3 or t[a + 1] != ".":
        return
    name, field = t[a], t[a + 2]
    record = fields.get(local.get(name), {})
    if field not in record:
        return
    i = record[field]
    line = s.pos(s.starts[i])[0]
    j = i + 1
    while j < len(t) and s.pos(s.starts[j])[0] == line:
        j += 1
    expanded = []
    for w in t[i:j]:
        if w in record:
            expanded.extend([name, "."])
        expanded.append(w)
    x, y = s.unwrap(*d.parts("ensures")[0])
    if expanded == t[x:y]:
        s.emit(
            d,
            2,
            a,
            b,
            "The conclusion is read directly from a proof field. Check its producers.",
            related=[(i - 2, j)],
            field=field,
            record=local[name],
            operation="proof projection",
        )


def scan_source(text: str | bytes, path="input.lean"):
    s = Source(text, path, "lean")
    fields, binders = _read(s)
    for i, d in enumerate(owners(s)):
        w = s.words[i]
        if w in _HARD | {"unsafe", "native_decide"}:
            s.emit(
                d,
                0,
                i,
                i + 1,
                "Review this Lean trust dependency and its elaborated axiom closure.",
                token=w,
                block=w in _HARD,
            )
    for d in s.decls:
        guards(s, d)
        _projection(s, d, fields, binders.get(d.start, {}))
        frames(s, d)
    return s.result()


def scan_file(path):
    p = Path(path)
    with p.open("rb") as f:
        return scan_source(f.read(MAX_BYTES + 1), p.name)
