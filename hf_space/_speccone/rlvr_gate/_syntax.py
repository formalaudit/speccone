"""Small source AST for Lean declarations. No elaboration, evaluation or imports."""

from __future__ import annotations

import re
from bisect import bisect_right
from dataclasses import dataclass

from ..parser import HASH_COMMANDS, local_binding

Tokens = tuple[str, ...]
# Retain the original spelling of identifiers, numerals and literals. In particular,
# normalizing "x : String := ..." must not normalize the contents of the string.
_IDENT = r"(?:[^\W\d][\w'?!₀-₉′ₐ-ₜ]*|«[^»]*»)"
_WORD = rf"{_IDENT}(?:\.(?:{_IDENT}|\d+))*"
_LEX = re.compile(
    r"""\s*(--[^\n\r]*|/-|r\#*"|"{3}|"|'(?:\\(?:u\{[0-9a-fA-F]+\}|x[\da-fA-F]{2}|.)|[^'\\\n])'|"""
    + r"(?:``?)?"
    + _WORD
    + r"|\d+(?:\.\d+)?|:=|=>|->|<->|::|!=|==|<=|>=|\|>|<\||.|\Z)",
    re.DOTALL,
)
_BLOCK = re.compile(r"/-|-/")


def _literal_end(src: str, pos: int, marker: str) -> int:
    if marker.startswith("r"):
        end_marker = '"' + marker[1:-1]
        k = src.find(end_marker, pos)
        return k + len(end_marker) if k >= 0 else -1
    while True:
        k = src.find(marker, pos)
        if k < 0:
            return -1
        j = k
        while j > pos and src[j - 1] == "\\":
            j -= 1
        if (k - j) % 2 == 0:
            return k + len(marker)
        pos = k + 1


def lex(src: str) -> tuple[Tokens, list[int], str]:
    """Return tokens, byte-independent character offsets, and a lexical issue."""
    words, offsets = [], []
    # Skip preceding whitespace in the regex engine. Restart its iterator only
    # when a nested comment or literal requires a non-regular scan.
    pos = 0
    while pos < len(src):
        for match in _LEX.finditer(src, pos):
            token = match[1]
            if not token:
                return tuple(words), offsets, ""
            if token == "«":
                return tuple(words), offsets, "unterminated quoted identifier"
            if token[0] == "-" and token.startswith("--"):
                continue
            if token == "/-":
                depth = 1
                for mark in _BLOCK.finditer(src, match.end()):
                    depth += 1 if mark[0] == "/-" else -1
                    if not depth:
                        pos = mark.end()
                        break
                if depth:
                    return tuple(words), offsets, "unterminated block comment"
                break
            start = match.start(1)
            if token[-1] == '"':
                pos = _literal_end(src, match.end(), token)
                if pos < 0:
                    return tuple(words), offsets, "unterminated string"
                words.append(src[start:pos])
                offsets.append(start)
                break
            words.append(token)
            offsets.append(start)
        else:
            break
    return tuple(words), offsets, ""


OPEN = {"(", "[", "{", "⟨", "⦃", "⟪"}
CLOSE = {")", "]", "}", "⟩", "⦄", "⟫"}
THEOREMS = {"theorem", "lemma", "example"}
STRUCTURES = {"structure", "class", "inductive"}
DEFS = {"def", "abbrev", "opaque", "instance"}
_DECL = THEOREMS | STRUCTURES | DEFS | {"axiom"}
_COMMAND = _DECL | {
    "namespace",
    "section",
    "end",
    "variable",
    "variables",
    "include",
    "omit",
    "import",
    "open",
    "export",
    "set_option",
    "attribute",
    "universe",
    "universes",
    "syntax",
    "elab",
    "macro",
    "macro_rules",
    "notation",
    "initialize",
    "deriving",
    "infix",
    "infixl",
    "infixr",
    "prefix",
    "postfix",
    "mutual",
    "structure",
    "noncomputable",
    "protected",
    "private",
    "public",
    "unsafe",
    "partial",
    "local",
    "scoped",
    "register_option",
}


def _separator(ts: Tokens) -> int:
    """Do not confuse bars in |x| or a type-level let with the proof boundary."""
    depth = lets = 0
    first_bar = len(ts)
    for i, t in enumerate(ts):
        if t in OPEN:
            depth += 1
        elif t in CLOSE and depth:
            depth -= 1
        elif depth == 0:
            if t == "let":
                lets += 1
            elif t == ":=" and lets:
                lets -= 1
            elif t == ":=" or t == "where":
                return i
            elif t == "|" and first_bar == len(ts):
                first_bar = i
    return first_bar


def outside(ts: Tokens, targets: set[str]) -> int:
    """First occurrence outside bracketed groups, or len(ts)."""
    depth = 0
    for i, t in enumerate(ts):
        if depth == 0 and t in targets:
            return i
        if t in OPEN:
            depth += 1
        elif t in CLOSE and depth:
            depth -= 1
    return len(ts)


def close_at(ts: Tokens, start: int) -> int:
    depth = 1
    for i in range(start + 1, len(ts)):
        t = ts[i]
        if t in OPEN:
            depth += 1
        elif t in CLOSE:
            depth -= 1
            if depth == 0:
                return i
    return len(ts)


def strip_parens(ts: Tokens) -> Tokens:
    # Cap work even on a maliciously nested expression.
    for _ in range(8):
        if len(ts) <= 2 or ts[0] != "(" or close_at(ts, 0) != len(ts) - 1:
            break
        ts = ts[1:-1]
    return ts


def binders(header: Tokens, *, skip_instances=False) -> tuple[tuple[str, Tokens], ...]:
    result = []
    i = 0
    while i < len(header) and header[i] in OPEN:
        j = close_at(header, i)
        block = header[i + 1 : j]
        k = outside(block, {":"})
        if k < len(block) and not (skip_instances and header[i] == "["):
            typ = block[k + 1 :]
            result.extend((x, typ) for x in block[:k])
        i = j + 1
    return tuple(result)


def _fields(body: Tokens, line_starts: set[int]) -> tuple[tuple[str, Tokens], ...]:
    starts = []
    depth = 0
    for i, t in enumerate(body):
        if t in OPEN:
            depth += 1
        elif t in CLOSE and depth:
            depth -= 1
        elif not depth and (not i or i in line_starts or body[i - 1] == ";"):
            if _LEX_NAME.fullmatch(t):
                starts.append(i)
    out = []
    for i, j in zip(starts, starts[1:] + [len(body)]):
        chunk = body[i + 1 : j]
        colon = outside(chunk, {":"})
        if colon < len(chunk):
            out.append((body[i], chunk[colon + 1 :]))
    return tuple(out)


_LEX_NAME = re.compile(_WORD)


@dataclass(frozen=True, slots=True)
class Declaration:
    kind: str
    name: str
    header: Tokens
    body: Tokens
    line: int
    separator: str
    fields: tuple[tuple[str, Tokens], ...] = ()
    start: int = 0
    end: int = 0
    hidden: bool = False

    @property
    def short(self) -> str:
        return self.name.rsplit(".", 1)[-1]

    @property
    def result(self) -> Tokens:
        return self.header[outside(self.header, {":"}) + 1 :]

    @property
    def is_prop(self) -> bool:
        return self.kind in THEOREMS or self.result == ("Prop",)


@dataclass(frozen=True, slots=True)
class Source:
    tokens: Tokens
    declarations: tuple[Declaration, ...]
    problem: str
    offsets: list[int]
    newlines: list[int]

    def line(self, index: int) -> int:
        return bisect_right(self.newlines, self.offsets[index]) + 1


def parse(src: str) -> Source:
    ts, offsets, problem = lex(src)
    newlines = [m.start() for m in re.finditer("\n", src)]
    commands = []
    depth = 0
    for i, token in enumerate(ts):
        if token in OPEN:
            depth += 1
        elif token in CLOSE:
            if depth:
                depth -= 1
            else:
                problem = problem or "unbalanced delimiters"
        elif depth == 0:
            if token == "#" and i + 1 < len(ts) and ts[i + 1] in HASH_COMMANDS:
                commands.append(i)
            elif token in _COMMAND and not (
                token == "axiom" and i and i + 1 < len(ts) and local_binding(ts[i - 1], ts[i + 1])
            ):
                commands.append(i)
            elif token == "@" and ts[i + 1 : i + 2] == ("[",):
                commands.append(i)
    if depth:
        problem = problem or "unbalanced delimiters"
    scope = []
    # In a Lean module unmarked declarations are private outside public sections.
    public = [ts[:1] != ("module",)]
    decls = []
    for i, j in zip(commands, commands[1:] + [len(ts)]):
        kind = ts[i]
        a = i
        while a > 0 and ts[a - 1] in {
            "private",
            "public",
            "protected",
            "noncomputable",
            "unsafe",
            "meta",
        }:
            a -= 1
        modifiers = ts[a:i]
        exposed = "private" not in modifiers and (public[-1] or "public" in modifiers)
        if kind in {"namespace", "section", "mutual"}:
            public.append(exposed)
            scope.append(ts[i + 1] if kind == "namespace" and i + 1 < j else "")
        elif kind == "end":
            if scope:
                scope.pop()
                public.pop()
        elif kind in _DECL and i + 1 < j:
            line = bisect_right(newlines, offsets[i]) + 1
            start = i + 1
            if kind == "example" or (kind == "instance" and ts[start] in OPEN | {":"}):
                name = f"<{kind}@{line}>"
            else:
                name = ts[start]
                start += 1
            if name.startswith("_root_."):
                name = name[7:]
            else:
                name = ".".join(x for x in (*scope, name) if x)
            # Universe parameters, when present, stay in the header.
            chunk = ts[start:j]
            k = _separator(chunk)
            header = chunk[:k]
            sep = chunk[k] if k < len(chunk) else ""
            body = chunk[k + 1 :]
            fields = ()
            if kind in STRUCTURES:
                first = start + k + 1
                line_starts = {
                    p - first
                    for p in range(first + 1, j)
                    if "\n" in src[offsets[p - 1] : offsets[p]]
                }
                fields = _fields(body, line_starts)
            decls.append(
                Declaration(
                    kind,
                    name,
                    header,
                    body,
                    line,
                    sep,
                    fields,
                    offsets[i],
                    offsets[j - 1] + len(ts[j - 1]),
                    not exposed,
                )
            )
    return Source(ts, tuple(decls), problem, offsets, newlines)


def normalize_signature(signature: str) -> Tokens:
    """A full declaration, the binder-and-result suffix, or just a result type."""
    src = parse(signature)
    if src.problem or not src.tokens:
        raise ValueError("expected a complete, nonempty Lean signature")
    if src.declarations and src.declarations[0].kind in THEOREMS:
        header = src.declarations[0].header
    else:
        header = src.tokens
    if not header:
        raise ValueError("missing theorem result")
    if outside(header, {":"}) == len(header) or header[0] in {"∀", "∃", "forall", "fun"}:
        header = (":",) + header
    if not header or header[-1] == ":":
        raise ValueError("missing theorem result")
    return header
