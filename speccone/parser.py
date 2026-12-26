"""Position-preserving Lean lexer, declaration index and local dependency graph.

This module never executes Lean, imports project code or extracts archive entries.
Source resolution is conservative. The authoritative constant edges are in export_ir.
"""

from __future__ import annotations

import os
import re
import sys
import tarfile
from bisect import bisect_right
from collections import defaultdict
from collections.abc import Iterable, Iterator
from dataclasses import dataclass, field
from pathlib import Path, PurePosixPath

from .canonical import sha

EXCLUDED = re.compile(
    r"(?:^|[/_-])(?:restricted|confidential|priv\w*|C[0-9]{3})(?:[/_.-]|$)", re.IGNORECASE
)
SKIP_DIRS = {".git", ".lake", ".work", "node_modules", ".venv", "build", "dist"}
MAX_FILE = 64 << 20
MAX_SOURCES = 512 << 20


def eligible(path: str) -> bool:
    return not EXCLUDED.search(path) and not SKIP_DIRS.intersection(PurePosixPath(path).parts)


def excluded_path(path: Path) -> bool:
    """Check both spellings, ignoring only the OS-owned prefix of Darwin's aliases."""
    resolved = path.resolve()

    def excluded(p):
        if sys.platform == "darwin":
            for alias in (Path("/tmp"), Path("/var")):
                target = alias.resolve()
                if p.is_relative_to(target):
                    p = alias / p.relative_to(target)
                    break
        return bool(EXCLUDED.search(str(p)))

    return path.is_symlink() or excluded(path) or excluded(resolved)


class Sources(dict):
    """Normalized text plus raw-byte hashes and line offsets for provenance."""

    def __init__(self):
        super().__init__()
        self.hashes = {}
        self.raw = {}
        self.lines = {}


def read_sources(repo: str | Path) -> dict[str, str]:
    root = Path(repo)
    if excluded_path(root):
        raise ValueError("Excluded source root")
    root = root.resolve(strict=True)
    result = Sources()
    total = 0

    def add(name, size, read):
        nonlocal total
        total += size
        if size > MAX_FILE or total > MAX_SOURCES:
            raise ValueError("Lean source size limit exceeded")
        if name in result:
            raise ValueError(f"Duplicate source path {name}")
        data = read()
        result.raw[name] = data
        result.hashes[name] = sha(data)
        result.lines[name] = [0] + [m.end() for m in re.finditer(b"\n", data)] + [len(data)]
        result[name] = data.decode("utf-8-sig").replace("\r\n", "\n")

    if root.is_dir():
        archives = []
        for parent, dirs, files in os.walk(root, followlinks=False):
            base = Path(parent)
            dirs[:] = sorted(
                d
                for d in dirs
                if eligible(d)
                and not (base / d).is_symlink()
                and (base / d).resolve().is_relative_to(root)
            )
            for name in sorted(files):
                if not eligible(name):
                    continue
                path = base / name
                if (
                    path.is_symlink()
                    or not path.resolve().is_relative_to(root)
                    or not path.is_file()
                ):
                    continue
                if name.endswith((".tar.gz", ".tgz")):
                    archives.append(path)
                if name.endswith(".lean") and name != "lakefile.lean":
                    add(path.relative_to(root).as_posix(), path.stat().st_size, path.read_bytes)
        if not result and len(archives) == 1:
            return read_sources(archives[0])
    elif root.suffix == ".lean":
        add(root.name, root.stat().st_size, root.read_bytes)
    else:
        with tarfile.open(root, "r|*") as tar:
            for member in tar:
                name = PurePosixPath(member.name)
                if not member.isfile() or not eligible(member.name) or name.suffix != ".lean":
                    continue
                if name.is_absolute() or ".." in name.parts or "\\" in member.name:
                    raise ValueError("Unsafe archive member path")
                if name.name != "lakefile.lean":
                    add(str(name), member.size, lambda entry=member: tar.extractfile(entry).read())
    if not result:
        raise ValueError("No Lean sources found. Select a source directory or one archive.")
    return result


# A quoted identifier is a single component, even if it contains punctuation.
SEG = r"(?:«[^»\n]*»|[^\W\d][\w'?!\u0300-\u036f₀-₉]*)"
ID = rf"{SEG}(?:\.{SEG})*"
IDENT = re.compile(ID)
TOKEN = re.compile(ID + r"|[0-9]+(?:\.[0-9]+)?|:=|=>|->|<->|↔|⟨|⟩|[^\s]")
LEX = re.compile(
    r"""--|/-|«[^»\n]*»|(?<!\w)r[#]*"|"{3}|"|(?<![\w'])'(?:\\.|[^\\'\n])'""" + rf"|``?{ID}"
)
NEST = re.compile(r"/-|-/")
NORMAL_END = re.compile(r'\\.|"', re.DOTALL)


def mask(source: str) -> str:
    """Erase comments and literals, retaining offsets and newlines."""
    chunks = []
    at = cursor = 0
    while m := LEX.search(source, cursor):
        start, cursor = m.span()
        marker = m[0]
        if marker[0] == "«":
            continue
        if marker == "--":
            cursor = source.find("\n", cursor)
            if cursor == -1:
                cursor = len(source)
        elif marker == "/-":
            level = 1
            while level:
                hit = NEST.search(source, cursor)
                if not hit:
                    raise ValueError(f"Unterminated block comment at offset {start}")
                cursor = hit.end()
                level += 1 if hit[0] == "/-" else -1
        elif marker == '"':
            while True:
                hit = NORMAL_END.search(source, cursor)
                if not hit:
                    raise ValueError(f"Unterminated string at offset {start}")
                cursor = hit.end()
                if hit[0] == '"':
                    break
        elif marker[0] not in ("'", "`"):
            end = '"' + marker[1:-1] if marker.startswith("r") else marker
            cursor = source.find(end, cursor)
            if cursor == -1:
                raise ValueError(f"Unterminated raw string at offset {start}")
            cursor += len(end)
        chunks.extend((source[at:start], re.sub(r"[^\n]", " ", source[start:cursor])))
        at = cursor
    chunks.append(source[at:])
    return "".join(chunks)


@dataclass(frozen=True, slots=True)
class Token:
    text: str
    start: int
    line: int
    column: int


def tokenize(source: str) -> Iterator[Token]:
    text = mask(source)
    breaks = [-1] + [m.start() for m in re.finditer("\n", text)]
    for m in TOKEN.finditer(text):
        line = bisect_right(breaks, m.start())
        yield Token(m[0], m.start(), line, m.start() - breaks[line - 1])


PAIRS = {"(": ")", "[": "]", "{": "}", "⟨": "⟩", "⦃": "⦄"}
CLOSE = set(PAIRS.values())


def toplevel(text: str):
    depth = 0
    for m in TOKEN.finditer(text):
        if m[0] in CLOSE:
            depth -= 1
        if not depth:
            yield m
        if m[0] in PAIRS:
            depth += 1


def result_type(signature: str) -> str:
    for m in toplevel(signature):
        if m[0] == ":":
            return signature[m.end() :].strip()
    return ""


@dataclass(slots=True)
class Field:
    name: str
    type: str
    line: int
    is_prop: bool
    binder: str = ""


@dataclass(slots=True)
class Decl:
    name: str
    kind: str
    file: str
    line: int
    end_line: int
    namespace: str
    opens: tuple[str, ...]
    signature: str
    body: str
    source: str
    body_line: int
    private: bool = False
    fields: list[Field] = field(default_factory=list)
    constructors: list[str] = field(default_factory=list)
    type_deps: set[str] = field(default_factory=set)
    value_deps: set[str] = field(default_factory=set)
    context: tuple[str, ...] = ()
    parents: tuple[str, ...] = ()
    doc: str = ""
    included: tuple[str, ...] = ()
    aliases: tuple[tuple[str, str], ...] = ()
    omitted: tuple[str, ...] = ()
    scope: tuple[int, ...] = ()
    scoped_names: tuple[str, ...] = ()
    modifiers: tuple[str, ...] = ()
    attributes: str = ""
    hidden_names: tuple[str, ...] = ()

    @property
    def deps(self):
        return self.type_deps | self.value_deps

    @property
    def theorem(self):
        return self.kind in ("theorem", "lemma")

    @property
    def record(self):
        return self.kind in ("structure", "class")

    @property
    def type(self):
        return result_type(self.signature)

    @property
    def statement(self):
        return self.signature if self.theorem else self.signature + "\n" + self.body


@dataclass
class Module:
    path: str
    imports: list[str] = field(default_factory=list)
    declarations: list[Decl] = field(default_factory=list)
    exports: list[tuple[str, str]] = field(default_factory=list)
    clean: str = ""
    attributes: list[Decl] = field(default_factory=list)
    reexports: set[str] = field(default_factory=set)


DECLS = [
    "structure",
    "class",
    "inductive",
    "def",
    "abbrev",
    "theorem",
    "lemma",
    "instance",
    "axiom",
    "opaque",
]
COMMANDS = DECLS + [
    "namespace",
    "end",
    "section",
    "import",
    "open",
    "export",
    "variable",
    "variables",
    "universe",
    "universes",
    "attribute",
    "set_option",
    "example",
    "initialize",
    "builtin_initialize",
    "syntax",
    "notation",
    "local_notation",
    "macro",
    "macro_rules",
    "elab",
    "elab_rules",
    "infix",
    "infixl",
    "infixr",
    "prefix",
    "postfix",
    "deriving",
    "include",
    "omit",
    "mutual",
    "nonrec",
    "run_cmd",
    "register_option",
]
MODS = r"(?:(?:private|protected|noncomputable|unsafe|partial|public|meta|local|scoped|nonrec)\s+)*"
ATTRS = r"(?:@\[(?:[^\[\]]|\[[^\]]*\])*\]\s*)*"
# A bare hash is also a term prefix, including at the start of a result line.
HASH_COMMANDS = frozenset(
    "check check_failure eval print reduce guard guard_msgs guard_expr guard_target "
    "synth run exit help lint count_heartbeats time where assert_no_sorry "
    "find exact? min_imports list_options".split()
)
HASH_COMMAND = r"#(?:" + "|".join(map(re.escape, sorted(HASH_COMMANDS))) + ")"


def local_binding(prev, after):
    """Recognize a binding site without exempting its RHS or later proof holes."""
    return prev in {"let", "have", "mut"} and after in {":", ":=", "←"}


COMMAND = re.compile(
    rf"^(?P<indent>[ \t]*){ATTRS}(?P<mod>{MODS})(?P<cmd>{'|'.join(COMMANDS)}|{HASH_COMMAND})\b",
    re.MULTILINE,
)
_INLINE = re.compile(COMMAND.pattern.removeprefix("^"))
_SCOPED = re.compile(rf"[ \t]+(?:(?:\[[^\]\n]*\]|{ID})[ \t]+)+?in[ \t]+")


def _commands(text):
    for command in COMMAND.finditer(text):
        yield command
        while command["cmd"] in ("include", "omit"):
            scope = _SCOPED.match(text, command.end())
            if not scope or not (command := _INLINE.match(text, scope.end())):
                break
            yield command


FIELD = re.compile(
    rf"(?m)(?:^|;)[ \t]*(?:@\[[^\]]+\]\s*)?(?:private\s+)?"
    rf"(?P<br>[\[({{]?)(?P<names>{SEG}(?:[ \t]+{SEG})*)[ \t]*(?=[(:{{\[])"
)
PROP = re.compile(
    r"^(?:Prop|True|False|Nonempty|Exists|∀|∃|¬|Not\b|Eq\b|Iff\b|"
    r"Is[A-Z]|Disjoint\b|Convex\b|Continuous\b|Injective\b|Function.Injective\b)"
    r"|[=<>≤≥≠∧∨↔∈∉⊆∣]"
)
BIND = re.compile(rf"[\(\[{{⦃]\s*({SEG}(?:[ \t]+{SEG})*)\s*:(?!=)")


def _section_groups(text):
    """Balanced groups preserve notation and nested type ascriptions verbatim."""
    groups = []
    start = None
    for m in toplevel(text):
        if m[0] in PAIRS:
            start = m.start()
        elif start is not None and m[0] in CLOSE:
            group = text[start : m.end()]
            start = None
            binder = BIND.match(group)
            if binder:
                names = tuple(IDENT.findall(binder[1]))
                domain = group[binder.end() : -1].strip()
            elif group[0] == "[":
                names = ("_",)
                domain = group[1:-1].strip()
            else:
                continue
            groups.append((group[0], names, domain, group))
    return tuple(groups)


def _free_section_names(d, variables):
    """A theorem acquires parameters from its type, including nested quantifiers."""
    text = d.signature if d.theorem else d.signature + " := " + d.body
    if not variables:
        return set()
    names = set()
    bound = set()
    # Binder groups of the declaration and of a nested forall/lambda introduce
    # names in the surrounding scope. A parenthesized subterm has its own scope.
    stack = []
    binding = True
    pending = set()
    for m in TOKEN.finditer(text):
        t = m[0]
        if t in PAIRS:
            binder = BIND.match(text, m.start()) if binding else None
            new = set(IDENT.findall(binder[1])) if binder else set()
            stack.append((binding, bound, pending, new))
            bound = bound | new
            pending = set()
            binding = False
        elif t in CLOSE and stack:
            binding, bound, pending, new = stack.pop()
            bound = bound | new
        elif t in {"∀", "∃", "forall", "exists", "fun", "λ"}:
            binding = True
        elif t in {":", ",", "=>", ":=", "where"}:
            binding = False
            bound.update(pending)
            pending.clear()
        else:
            head = t.partition(".")[0]
            if head in variables and head not in bound:
                if binding:
                    pending.add(head)
                else:
                    names.add(head)
    return names


def _fields(body: str, line: int) -> tuple[list[Field], list[str]]:
    ctors = []
    ctor = re.search(rf"(?m)^[ \t]*({SEG})\s*::", body)
    if ctor:
        ctors.append(ctor[1])
        body = body[: ctor.start()] + re.sub("[^\n]", " ", ctor[0]) + body[ctor.end() :]
    matches = list(FIELD.finditer(body))
    if not matches:
        return [], ctors or ["mk"]

    def indent(m):
        return len(m[0]) - len(m[0].lstrip(" \t"))

    base = indent(matches[0])
    matches = [m for m in matches if indent(m) == base or m[0].startswith(";")]
    fields = []
    for i, m in enumerate(matches):
        rest = body[m.end() : matches[i + 1].start() if i + 1 < len(matches) else len(body)].strip()
        if m["br"] and rest.endswith(PAIRS[m["br"]]):
            rest = rest[:-1]
        colon = next((t for t in toplevel(rest) if t[0] == ":"), None)
        if not colon:
            continue
        ty = rest[colon.end() :].strip()
        default = next((t for t in toplevel(ty) if t[0] == ":="), None)
        if default:
            ty = ty[: default.start()].rstrip()
        tail = re.split(r"→|->", ty)[-1].strip()
        prop = bool(
            PROP.search(tail)
            or PROP.match(ty)
            or any(f.name == tail and f.type == "Prop" for f in fields)
        )
        for name in m["names"].split():
            fields.append(
                Field(
                    name,
                    ty,
                    line + body.count("\n", 0, m.start("names")),
                    prop,
                    rest[: colon.start()].strip(),
                )
            )
    return fields, ctors or ["mk"]


def _split(text: str, kind: str):
    lets = 0
    for m in toplevel(text):
        if m[0] in ("let", "have"):
            lets += 1
        if m[0] == ":=" and lets:
            lets -= 1
            continue
        if m[0] == "|" and kind != "inductive":
            # Absolute values occur at top level in many mathematical signatures.
            # An equation clause instead has an arrow after the leading separator.
            tail = text[m.end() :].split("\n", 1)[0]
            if not re.match(r"[^|]*?=>", tail) or ":=" in tail.split("=>", 1)[0]:
                continue
        if m[0] in (":=", "where", "|"):
            return m.start(), m.start() if m[0] == "|" else m.end()
    return len(text), len(text)


def parse_source(source: str, path: str = "Main.lean") -> Module:
    mod = Module(path, clean=mask(source))
    text = mod.clean
    breaks = [i.start() for i in re.finditer("\n", text)]

    def line(i):
        return bisect_right(breaks, i - 1) + 1

    ns = ""
    opens, stack, context = [], [], []
    commands = list(_commands(text))
    scoped_opens = []
    aliases, scoped_aliases = [], []
    included, omitted = set(), set()
    scope, scope_names, once_names = [], [], []
    hidden, once_hidden = [], []
    one_command = None
    public = re.match(r"\s*module(?:[^\S\n]*\n|$)", text) is None
    for i, m in enumerate(commands):
        cmd = m["cmd"]
        if cmd not in DECLS and cmd not in {"include", "omit", "open", "set_option"}:
            one_command = None
        mods = m["mod"].split()
        exposed = "private" not in mods and (public or "public" in mods)
        start = m.end()
        end = commands[i + 1].start() if i + 1 < len(commands) else len(text)
        first = text[start:end].split("\n", 1)[0].strip()
        arg = IDENT.match(first)
        if cmd == "import":
            names = [n for n in IDENT.findall(first) if n not in {"all", "meta"}]
            mod.imports.extend(names)
            if exposed:
                mod.reexports.update(names)
        elif cmd in ("namespace", "section", "mutual"):
            stack.append(
                (
                    ns,
                    len(opens),
                    len(context),
                    len(aliases),
                    included.copy(),
                    omitted.copy(),
                    len(scope_names),
                    len(hidden),
                    public,
                )
            )
            scope.append(m.start())
            public = exposed
            if cmd == "namespace" and arg:
                ns = ".".join(filter(None, (ns, arg[0])))
        elif cmd == "end":
            if stack:
                ns, op, vc, ac, included, omitted, sc, hc, public = stack.pop()
                scope.pop()
                del scope_names[sc:]
                del hidden[hc:]
                del aliases[ac:]
                del opens[op:]
                del context[vc:]
        elif cmd == "open":
            scoped = bool(re.search(r"\bin\s*$", first))
            if first.startswith("scoped "):
                active = once_names if scoped else scope_names
                active.extend(n for n in IDENT.findall(first[7:]) if n != "in")
            elif only := re.fullmatch(rf"({ID})\s*\(([^()]+)\)(?:\s+in)?", first):
                active = scoped_aliases if scoped else aliases
                active.extend((n, only[1] + "." + n) for n in IDENT.findall(only[2]))
            elif rename := re.fullmatch(rf"({ID})\s+renaming\s+(.+?)(?:\s+in)?", first):
                active = scoped_aliases if scoped else aliases
                for pair in rename[2].split(","):
                    if item := re.fullmatch(rf"\s*({ID})\s*(?:→|->)\s*({ID})\s*", pair):
                        active.append((item[2], rename[1] + "." + item[1]))
            else:
                active = scoped_opens if scoped else opens
                active.extend(IDENT.findall(re.split(r"\(|\b(?:hiding|in)\b", first)[0]))
                if hide := re.fullmatch(rf"({ID})\s+hiding\s+(.+?)(?:\s+in)?", first):
                    (once_hidden if scoped else hidden).extend(
                        hide[1] + "." + n for n in IDENT.findall(hide[2])
                    )
        elif cmd in ("include", "omit"):
            names = [
                " ".join(TOKEN.findall(x)) for x in re.findall(rf"\[[^\]]*\]|{ID}", text[start:end])
            ]
            if names and names[-1] == "in":
                names.pop()
                if one_command is None:
                    one_command = (included.copy(), omitted.copy())
                current, excluded = one_command
            else:
                current, excluded = included, omitted
            if cmd == "include":
                current.update(names)
                excluded.difference_update(names)
            else:
                current.difference_update(names)
                excluded.update(names)
        elif cmd == "attribute":
            # Retain the registration site: visibility can differ from the def's.
            mod.attributes.append(
                Decl(
                    "",
                    cmd,
                    path,
                    line(start),
                    line(end),
                    ns,
                    tuple(opens + scoped_opens),
                    text[start:end].strip(),
                    "",
                    "",
                    line(start),
                    not exposed,
                    aliases=tuple(aliases + scoped_aliases),
                    scope=tuple(scope),
                    scoped_names=tuple(scope_names + once_names),
                    modifiers=tuple(mods),
                    hidden_names=tuple(hidden + once_hidden),
                )
            )
            once_hidden.clear()
            once_names.clear()
            scoped_opens.clear()
            scoped_aliases.clear()
        elif cmd == "export" and arg:
            mod.exports.extend((ns, arg[0] + "." + x) for x in IDENT.findall(first[arg.end() :]))
        elif cmd in ("variable", "variables"):
            context.append(text[start:end].strip())
        elif cmd in DECLS:
            off = (
                re.compile(r"\s*(?:\(\s*priority\s*:=\s*[^)]+\)\s*)?").match(text, start, end).end()
            )
            nm = IDENT.match(text, off, end)
            if nm:
                name = nm[0]
                off = nm.end()
            elif cmd == "instance":
                name = f"_instance_{Path(path).stem}_{line(off)}"
            else:
                continue
            name = name[7:] if name.startswith("_root_.") else ".".join(filter(None, (ns, name)))
            raw = text[off:end]
            left, right = _split(raw, cmd)
            finish = end - len(raw) + len(raw.rstrip())
            # Keep the complete source of literal-valued definitions in the dossier.
            tail = source[off:end].rstrip()
            if not raw[right:].strip() and tail:
                finish = max(finish, off + len(tail))
            sig = raw[:left].strip()
            body = raw[right:].rstrip()
            d = Decl(
                name,
                cmd,
                path,
                line(m.start("cmd")),
                line(max(m.start(), finish - 1)),
                ns,
                tuple(opens + scoped_opens),
                sig,
                body,
                source[m.start() : finish].strip(),
                line(off + right),
                not exposed,
                context=tuple(context),
                included=tuple(sorted(included if one_command is None else one_command[0])),
                omitted=tuple(sorted(omitted if one_command is None else one_command[1])),
                aliases=tuple(aliases + scoped_aliases),
                scope=tuple(scope),
                scoped_names=tuple(scope_names + once_names),
                modifiers=tuple(mods),
                attributes=text[m.start() : m.start("mod")].strip(),
                hidden_names=tuple(hidden + once_hidden),
            )
            # Retain only adjacent documentation for optional paper alignment.
            # It never contributes tokens, dependencies or a proof of coverage.
            before = source[max(0, m.start() - 4096) : m.start()].rstrip()
            if before.endswith("-/") and "/--" in before:
                d.doc = before.rsplit("/--", 1)[-1][:-2].strip()
            if d.record:
                d.fields, d.constructors = _fields(body, d.body_line)
                props = {
                    n
                    for g in re.findall(
                        rf"[({{]\s*({SEG}(?:[ \t]+{SEG})*)\s*:\s*Prop\b", " ".join((*context, sig))
                    )
                    for n in g.split()
                }
                for f in d.fields:
                    if re.split(r"→|->", f.type)[-1].strip() in props:
                        f.is_prop = True
            elif cmd == "inductive":
                d.constructors = re.findall(rf"\|\s*({SEG})", body)
            mod.declarations.append(d)
            once_hidden.clear()
            once_names.clear()
            scoped_opens.clear()
            scoped_aliases.clear()
            one_command = None
    return mod


def closure(roots: Iterable[str], edges) -> set[str]:
    todo, seen = list(roots), set()
    while todo:
        name = todo.pop()
        if name not in seen:
            seen.add(name)
            todo.extend(edges(name))
    return seen


class Project:
    def __init__(self, sources: dict[str, str]):
        self.raw = (
            sources.raw
            if isinstance(sources, Sources)
            else {k: v.encode() for k, v in sources.items()}
        )
        self.hashes = (
            sources.hashes
            if isinstance(sources, Sources)
            else {k: sha(v.encode()) for k, v in sources.items()}
        )
        self.lines = (
            sources.lines
            if isinstance(sources, Sources)
            else {
                k: [0] + [m.end() for m in re.finditer(b"\n", v.encode())] + [len(v.encode())]
                for k, v in sources.items()
            }
        )
        self.modules = {p: parse_source(s, p) for p, s in sorted(sources.items())}
        self.source_bytes = sum(len(s.encode()) for s in sources.values())
        self.decls: dict[str, Decl] = {}
        self.diagnostics: list[str] = []
        self.ambiguous: set[tuple[str, str]] = set()
        self.symbols: dict[str, list[str]] = defaultdict(list)
        self._resolution = {}
        self._contexts = {}
        self._section_groups = {}
        paths = defaultdict(list)
        for p, module in self.modules.items():
            parts = p[:-5].split("/")
            for idx in range(len(parts)):
                paths[".".join(parts[idx:])].append(p)
            for d in module.declarations:
                base = d.name
                if base in self.decls:
                    d.name = f"{base}@{p}:{d.line}"
                    if not d.private and not self.decls[base].private:
                        self.diagnostics.append(f"Duplicate source name {base} in {p}:{d.line}")
                self.decls[d.name] = d
                self.symbols[base].append(d.name)
                for sub in d.constructors + [f.name for f in d.fields]:
                    self.symbols[base + "." + sub].append(d.name)
        if not self.decls:
            self.diagnostics.append("No recognized declarations")
        self.imports, reexports = {}, {}
        for p, mod in self.modules.items():
            direct, reexports[p] = set(), set()
            for name in mod.imports:
                targets = paths.get(name, [])
                # Some distribution mirrors flatten Foo/Bar.lean next to Foo.lean.
                if not targets and "." in name and name.split(".")[0] + ".lean" in self.modules:
                    targets = paths.get(name.split(".")[-1], [])
                if len(targets) == 1:
                    direct.add(targets[0])
                    if name in mod.reexports:
                        reexports[p].add(targets[0])
                elif len(targets) > 1:
                    self.diagnostics.append(f"Ambiguous import {name} in {p}")
            self.imports[p] = direct
        self.visible = {
            p: {p} | closure(self.imports[p], reexports.__getitem__) for p in self.modules
        }
        self.exports = set()
        for p, mod in self.modules.items():
            for ns, sym in mod.exports:
                for pre in _prefixes(ns):
                    matches = [
                        n
                        for n in self.symbols.get(pre + sym, ())
                        if self.decls[n].file in self.visible[p]
                    ]
                    if matches:
                        self.exports.update(matches)
                        self.symbols[(ns + "." if ns else "") + sym.split(".")[-1]].extend(matches)
                        break
        self._tails = {s.rsplit(".", 1)[-1] for s in self.symbols}
        self.instances = None
        if any(d.kind == "class" or "class" in d.attributes for d in self.decls.values()) or any(
            "class" in a.signature for m in self.modules.values() for a in m.attributes
        ):
            from .instance_index import InstanceIndex

            self.instances = InstanceIndex(self)
        predicates = {
            n.rsplit(".", 1)[-1]
            for n, d in self.decls.items()
            if d.kind in ("def", "abbrev", "inductive", "structure", "class") and d.type == "Prop"
        }
        for d in self.decls.values():
            if d.record and "extends" in d.signature:
                parent_names = []
                for group in d.signature.split("extends", 1)[1].split(","):
                    if match := IDENT.match(group.strip()):
                        n = self.resolve(d, match[0])
                        if n and self.decls[n].record:
                            parent_names.append(n)
                d.parents = tuple(parent_names)
            props = set(predicates)
            for f in d.fields:
                head = IDENT.match(re.split(r"→|->", f.type)[-1].strip())
                if head and head[0].rsplit(".", 1)[-1] in props:
                    f.is_prop = True
                if f.type == "Prop":
                    props.add(f.name)
            bound = {n for g in BIND.findall(d.signature) for n in g.split()}
            context = self.section_context(d)
            d.type_deps = self.refs(d, d.signature + " " + context, bound)
            d.value_deps = self.refs(d, d.body, bound)
            if d.record or d.kind == "inductive":
                d.type_deps.update(d.value_deps)
        if self.instances:
            self.instances.build()
        self.headlines = self._roots()

    def section_context(self, d):
        """Select individual section binders, including their type dependencies."""
        if not d.context:
            return ""
        if d.name in self._contexts:
            return self._contexts[d.name]
        groups = []
        for text in d.context:
            if text not in self._section_groups:
                self._section_groups[text] = _section_groups(text)
            groups.extend(self._section_groups[text])
        variables = {n for _, names, _, _ in groups for n in names} - {"_"}
        keys = _free_section_names(d, variables)
        keys.update(d.included)
        chosen = []
        for opening, names, domain, original in reversed(groups):
            selected = [n for n in names if n in keys]
            deps = {t.partition(".")[0] for t in TOKEN.findall(domain)} & variables
            if opening == "[":
                label = " ".join(TOKEN.findall(original))
                if label in d.omitted or set(names).intersection(d.omitted):
                    continue
                if label in d.included or (d.theorem or d.kind == "instance") and deps <= keys:
                    selected = names
            if not selected:
                continue
            if len(selected) == len(names):
                chosen.append(original)
            else:
                chosen.append(opening + " ".join(selected) + " : " + domain + PAIRS[opening])
            keys.difference_update(selected)
            keys.update(deps)
        result = " ".join(reversed(chosen))
        self._contexts[d.name] = result
        return result

    def resolve(self, d: Decl, ident: str) -> str | None:
        aliases = [real for local, real in d.aliases if local == ident] if d.aliases else ()
        if not aliases and ident.rsplit(".", 1)[-1] not in self._tails:
            return None
        key = (d.file, d.namespace, d.opens, d.aliases, d.hidden_names, ident)
        if key in self._resolution:
            return self._resolution[key]
        prefixes = _prefixes(d.namespace)
        if ident.startswith("_root_."):
            prefixes = [""]
            ident = ident[7:]
        candidates = [(pre + ident,) for pre in prefixes]
        if aliases:
            candidates.extend(tuple(pre + sym for sym in aliases) for pre in prefixes)
        if d.opens and not key[-1].startswith("_root_."):
            candidates.append(
                tuple(
                    pre + ns + "." + ident
                    for ns in d.opens
                    for pre in prefixes
                    if ns + "." + ident not in d.hidden_names
                )
            )
        found = None
        for group in candidates:
            matches = {
                n
                for spelling in group
                for n in self.symbols.get(spelling, ())
                if self.decls[n].file == d.file
                or (self.decls[n].file in self.visible[d.file] and not self.decls[n].private)
            }
            if matches:
                nearby = {n for n in matches if self.decls[n].file == d.file}
                matches = nearby or matches
                if len(matches) == 1:
                    found = next(iter(matches))
                else:
                    self.ambiguous.add((d.file, key[-1]))
                break
        self._resolution[key] = found
        return found

    def refs(self, d: Decl, text: str, bound=()) -> set[str]:
        result = set()
        receiver_types = {}
        for group in re.finditer(
            rf"[({{\[]\s*({SEG}(?:[ \t]+{SEG})*)\s*:\s*({ID})", " ".join((*d.context, d.signature))
        ):
            for var in group[1].split():
                receiver_types[var] = group[2]
        for word in set(IDENT.findall(text)):
            head, _, suffix = word.partition(".")
            if head in receiver_types and suffix:
                n = self.resolve(d, receiver_types[head] + "." + suffix)
            elif head in bound and receiver_types.get(head) != head:
                continue
            else:
                n = self.resolve(d, word)
            if n is None and "." in word and head not in bound:
                n = self.resolve(d, word.split(".", 1)[0])
            if n and n != d.name:
                result.add(n)
        return result

    def record_fields(self, name):
        """Return (owner, field) pairs, including projections inherited from parents."""
        todo, visited, emitted = [name], set(), set()
        while todo:
            owner = todo.pop()
            if owner in visited:
                continue
            visited.add(owner)
            rec = self.decls[owner]
            for f in rec.fields:
                if f.name not in emitted:
                    yield rec, f
                    emitted.add(f.name)
            todo.extend(reversed(rec.parents))

    def _roots(self) -> list[str]:
        imported = set().union(*self.imports.values())
        public = [d for d in self.decls.values() if d.theorem and not d.private]
        registers = {d.file for d in public if d.name.split(".")[-1] == "verified_bundle"}
        roots = {
            d.name
            for d in public
            if Path(d.file).stem
            in {"MainTheorem", "SpecGate", "Spec", "Main", "Exports", "Root", "Bundle"}
            or d.file in registers
            or d.file not in imported
            or d.name in self.exports
            or d.name.split(".")[-1] in {"verified_bundle", "MainTheorem", "main_theorem"}
        }
        if not roots:
            used = set().union(*(d.deps for d in public))
            roots = {d.name for d in public if d.name not in used}
        if not roots:
            self.diagnostics.append("No public theorem roots found")
        return sorted(roots)

    def cone(self, root: str, semantic=False, *, candidates=True) -> set[str]:
        def edges(n):
            d = self.decls[n]
            explicit = d.type_deps if semantic and d.theorem else d.deps
            if candidates and self.instances and n in self.instances.edges:
                return explicit | self.instances.edges[n]
            return explicit

        return closure([root], edges)


def _prefixes(ns: str):
    parts = ns.split(".") if ns else []
    return [".".join(parts[:i]) + "." for i in range(len(parts), 0, -1)] + [""]


def parse_repo(repo: str | Path) -> Project:
    return Project(read_sources(repo))
