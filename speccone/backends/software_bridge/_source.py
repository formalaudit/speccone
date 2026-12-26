"""Lossless positions and a deliberately small, non-executing token reader."""

from __future__ import annotations

import re
from bisect import bisect_right
from dataclasses import dataclass, field
from hashlib import sha256
from pathlib import PurePosixPath, PureWindowsPath

MAX_BYTES = 4 << 20
MAX_TOKENS = 250_000
PAIRS = {"(": ")", "[": "]", "{": "}"}
_PREFIX = {"dafny": "DFY", "verus": "VRS", "lean": "LEAN"}
_WORD = re.compile(r"(?:[^\W\d][\w'₀-₉]*|\d[\w]*)")
_RUST_WORD = re.compile(r"(?:[^\W\d]\w*|\d[\w]*)")
_RAW = re.compile(r'(?:br|cr|r)(#{0,255})"')
_CHAR = re.compile(r"'(?:[^'\\\n]|\\(?:u\{[0-9a-fA-F_]+\}|x[0-9A-Fa-f]{2}|.))'")
_OP = re.compile(r"<==>|==>|<==|&&&|\|\|\||=~=|===|!==|::|:=|=>|->|<=|>=|==|!=|&&|\|\||\.\.|[^\s]")


def relative_name(path):
    name = str(path)
    if (
        not name
        or name == "."
        or "\\" in name
        or ".." in PurePosixPath(name).parts
        or PurePosixPath(name).is_absolute()
        or PureWindowsPath(name).drive
        or any(ord(c) < 32 for c in name)
    ):
        raise ValueError("use a relative, project-local POSIX source path")
    return PurePosixPath(name).as_posix()


@dataclass
class Decl:
    name: str
    kind: str
    start: int
    ident: int
    header_end: int
    end: int
    body: int | None = None
    ghost: bool = False
    clauses: list[tuple[str, int, int]] = field(default_factory=list)
    attributes: list[tuple[int, int]] = field(default_factory=list)

    def parts(self, kind):
        return [(a, b) for k, a, b in self.clauses if k == kind]


class Source:
    """Indices refer to tokens. All ranges in this module are half-open."""

    def __init__(self, text, path, language):
        raw = text if isinstance(text, bytes) else text.encode("utf-8")
        if len(raw) > MAX_BYTES:
            raise ValueError("source exceeds the per-file size limit")
        self.text = raw.decode("utf-8")
        if "\0" in self.text:
            raise ValueError("NUL in source")
        self.path = relative_name(path)
        self.sha = sha256(raw).hexdigest()
        self.lang = language
        self.lines = [0] + [m.end() for m in re.finditer("\n", self.text)]
        self.words, self.starts, self.ends, self.byte_starts = [], [], [], []
        self.pairs, self.decls, self.hits, self.diagnostics = {}, [], [], []
        self._lex()
        self._balance()

    def problem(self, pos, reason):
        self.diagnostics.append(
            dict(file=self.path, line=bisect_right(self.lines, pos), message=reason)
        )

    def _lex(self):
        s = self.text
        lean = self.lang == "lean"
        rust = self.lang == "verus"
        line, block, close = ("--", "/-", "-/") if lean else ("//", "/*", "*/")
        word = _RUST_WORD if rust else _WORD
        i = int(s.startswith("\ufeff"))
        last = byte = 0
        while i < len(s):
            if s[i].isspace():
                i += 1
                continue
            if s.startswith(line, i):
                j = s.find("\n", i)
                i = len(s) if j < 0 else j
                continue
            start = i
            if s.startswith(block, i):
                depth = 1
                i += 2
                while i < len(s) and depth:
                    if s.startswith(block, i):
                        i += 2
                        depth += 1
                    elif s.startswith(close, i):
                        i += 2
                        depth -= 1
                    else:
                        i += 1
                if depth:
                    self.problem(start, "unterminated comment")
                continue
            raw = _RAW.match(s, i) if rust or lean else None
            char = _CHAR.match(s, i) if s[i] == "'" else None
            verbatim = self.lang == "dafny" and s.startswith('@"', i)
            if raw or (lean and s[i] == "«"):
                delimiter = '"' + raw[1] if raw else "»"
                j = s.find(delimiter, raw.end() if raw else i + 1)
                if j < 0:
                    self.problem(start, "unterminated raw literal or quoted name")
                    i = len(s)
                else:
                    i = j + len(delimiter)
            elif char:
                i = char.end()
            elif rust and s.startswith("r#", i) and (m := word.match(s, i + 2)):
                i = m.end()
            elif s[i] == '"' or verbatim:
                i += 1 + int(verbatim)
                while i < len(s):
                    if verbatim and s.startswith('""', i):
                        i += 2
                    elif s[i] == '"':
                        i += 1
                        break
                    elif s[i] == "\\" and not verbatim:
                        i += 2
                    else:
                        i += 1
                else:
                    self.problem(start, "unterminated string")
                    i = len(s)
            else:
                m = word.match(s, i) or _OP.match(s, i)
                i = m.end()
            byte += len(s[last:start].encode("utf-8"))
            last = start
            self.words.append(s[start:i])
            self.starts.append(start)
            self.byte_starts.append(byte)
            self.ends.append(i)
            if len(self.words) > MAX_TOKENS:
                raise ValueError("source exceeds the per-file token limit")

    def _balance(self):
        stack = []
        for i, w in enumerate(self.words):
            if w in PAIRS:
                stack.append(i)
                if len(stack) > 256:
                    raise ValueError("delimiter nesting exceeds 256")
            elif w in PAIRS.values():
                if stack and PAIRS[self.words[stack[-1]]] == w:
                    j = stack.pop()
                    self.pairs[i] = j
                    self.pairs[j] = i
                else:
                    self.problem(self.starts[i], "unmatched closing delimiter")
        for j in stack:
            self.problem(self.starts[j], "unclosed delimiter")

    def top(self, lo, hi):
        """Yield only outer tokens, including each opening delimiter."""
        while lo < hi:
            yield lo
            lo = max(lo, self.pairs.get(lo, lo)) + 1

    def unwrap(self, a, b):
        while a < b and self.words[a] == "(" and self.pairs.get(a) == b - 1:
            a, b = a + 1, b - 1
        return a, b

    def pos(self, offset):
        line = bisect_right(self.lines, offset)
        return line, offset - self.lines[line - 1] + 1

    def span(self, a, b):
        left, right = self.starts[a], self.ends[b - 1]
        line, column = self.pos(left)
        eline, ecol = self.pos(right)
        return dict(
            file=self.path,
            sha256=self.sha,
            span_byte_start=self.byte_starts[a],
            span_byte_end=self.byte_starts[b - 1] + len(self.words[b - 1].encode()),
            line=line,
            column=column,
            end_line=eline,
            end_column=ecol,
            quote=self.text[left:right],
        )

    def emit(self, d, tier, a, b, message, *, block=False, related=(), **evidence):
        anchor = self.span(a, b)
        name = d.name if d else "<file>"
        self.hits.append(
            dict(
                **anchor,
                rule=f"{_PREFIX[self.lang]}-T{tier}",
                language=self.lang,
                declaration=name,
                declaration_byte=self.byte_starts[d.start] if d else None,
                severity="error" if block else "warning",
                origin="source_guess",
                message=message,
                evidence=evidence,
                related=[self.span(x, y) for x, y in related],
                roots=[name],
                trust_block=block,
            )
        )

    def result(self):
        declarations = []
        if not self.decls and not self.diagnostics:
            self.problem(0, "no supported declarations")
        for d in self.decls:
            anchor = self.span(d.start, d.header_end)
            clauses = [
                dict(
                    kind=k,
                    **self.span(a, b),
                    token_hash=sha256("\0".join(self.words[a:b]).encode()).hexdigest(),
                )
                for k, a, b in d.clauses
            ]
            decl = dict(
                name=d.name,
                kind=d.kind,
                ghost=d.ghost,
                has_body=d.body is not None,
                identifier=self.span(d.ident, d.ident + 1),
                line=anchor["line"],
                anchor=anchor,
                signature=anchor["quote"],
                attributes=[self.span(a, b)["quote"] for a, b in d.attributes],
                clauses=clauses,
            )
            for kind in ("requires", "ensures", "reads", "modifies", "recommends", "invariant"):
                decl[kind] = [c["quote"] for c in clauses if c["kind"] == kind]
            declarations.append(decl)
        return dict(
            file=self.path,
            language=self.lang,
            sha256=self.sha,
            declarations=declarations,
            diagnostics=self.diagnostics,
            findings=sorted(self.hits, key=lambda f: (f["span_byte_start"], f["rule"])),
        )
