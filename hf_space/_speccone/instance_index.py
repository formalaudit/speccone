"""Local instance candidates, never a claim of Lean synthesis or proof use.

A bracket binder is still a parameter even when the environment offers a value.
Keep the candidate graph separate from explicit references and kernel edges.
"""

from __future__ import annotations

import re
from collections import defaultdict, deque
from dataclasses import dataclass

from .canonical import digest
from .obligation_match import argument_groups
from .parser import ID, IDENT, SEG, TOKEN, Decl, Project, toplevel

_MAX_GOALS = 128
_MAX_EDGES = 2048
_MAX_ARGUMENT = 4096
_ATTRIBUTE = re.compile(r"\[([^\]]+)\]")
_UNSAFE = re.compile(
    r"\b(?:sorry|sorryAx|admit|native_decide|unsafe|partial|implemented_by|extern)\b"
)
_FORWARD = re.compile(
    rf"(?:(?:by\s+)?(?:exact|apply|refine|simpa(?:\s+only)?\s+using)\s+|by\s+)?"
    rf"[@(\s]*({ID})"
)


def _groups(text):
    return argument_groups(TOKEN.findall(text))


def _strip(tokens):
    for _ in range(8):
        if not tokens or tokens[0] != "(" or len(argument_groups(tokens)) != 1:
            break
        tokens = tokens[1:-1]
    return tokens


def _binders(text):
    """Whole binder groups only, so an inner type ascription is not a binder name."""
    for group in _groups(text):
        if group[0] not in ("(", "{", "⦃", "["):
            continue
        if group[0] == "[" and (len(group) < 3 or group[2] != ":"):
            yield "_", group[0], group[1:-1], group
        elif ":" in group:
            split = group.index(":")
            names = group[1:split]
            if all(IDENT.fullmatch(n) for n in names):
                for name in names:
                    yield name, group[0], group[split + 1 : -1], group


def _header(d):
    return d.signature.removesuffix(d.type).rstrip().removesuffix(":")


def _attributes(text):
    for block in _ATTRIBUTE.findall(text):
        for attr in block.split(","):
            m = re.fullmatch(r"\s*(?:(local|scoped)\s+)?(-?instance|class)(?:\s+.*)?\s*", attr)
            if m:
                yield m[2], m[1] or "global"


@dataclass(frozen=True)
class Head:
    record: str
    args: tuple[str, ...]

    def substitute(self, env):
        # A recursive instance can duplicate its index on every step.
        parts, remaining = [], _MAX_ARGUMENT
        for arg in self.args:
            terms = []
            for t in arg.split():
                word = env.get(t, t)
                remaining -= len(word) + 1
                if remaining < 0:
                    return None
                terms.append(word)
            parts.append(" ".join(terms))
        return Head(self.record, tuple(parts))

    def label(self):
        return " ".join((self.record, *self.args))


@dataclass
class Candidate:
    decl: Decl
    site: Decl
    visibility: str
    head: Head
    variables: set[str]
    requires: list[Head]
    reasons: list[str]
    premises: list[str]

    def match(self, goal):
        if len(goal.args) != len(self.head.args):
            return None
        env = {}
        for pattern, target in zip(self.head.args, goal.args):
            if pattern in self.variables:
                if env.setdefault(pattern, target) != target:
                    return None
            else:
                left, right = pattern.split(), target.split()
                if len(left) != len(right):
                    return None
                for a, b in zip(left, right):
                    if (env.setdefault(a, b) if a in self.variables else a) != b:
                        return None
        return env

    def unavailable(self, project, root):
        site = self.site
        for d in (self.decl, site):
            if d.file == root.file:
                if d.line >= root.line:
                    return "declared_later"
            elif d.file not in project.visible[root.file]:
                return "not_imported"
            elif d.private:
                return "private"
        if self.visibility == "local":
            if site.file != root.file or root.scope[: len(site.scope)] != site.scope:
                return "out_of_scope"
        if self.visibility == "scoped":
            ns = site.namespace
            active = (*root.opens, *root.scoped_names, root.namespace)
            if not ns or not any(x == ns or x.startswith(ns + ".") for x in active):
                return "scope_not_open"
        return None


class InstanceIndex:
    """One project index. Resolve visible matching instances separately at each theorem."""

    def __init__(self, project: Project):
        self.p = project
        self.classes = {n for n, d in project.decls.items() if d.kind == "class"}
        self.by_class = defaultdict(list)
        self.bindings = {}
        self.edges = defaultdict(set)
        self._contexts = {}
        self._disabled = defaultdict(list)
        self._trust = {}

    def section_context(self, d):
        """Lean includes instance variables whose section dependencies are in scope."""
        if d.name in self._contexts:
            return self._contexts[d.name]
        entries = [b for v in d.context for b in _binders(v)]
        variables = {n for n, _, _, _ in entries} - {"_"}
        keys = {v.split(".")[0] for v in IDENT.findall(d.signature if d.theorem else d.statement)}
        keys.update(d.included)
        keys.difference_update(n for n, _, _, _ in _binders(_header(d)))
        chosen = set()
        for i in reversed(range(len(entries))):
            name, _, domain, group = entries[i]
            if (name != "_" and name in keys) or " ".join(group) in d.included:
                chosen.add(i)
                keys.update(t for t in domain if t in variables)
        for i, (name, kind, domain, group) in enumerate(entries):
            if kind != "[":
                continue
            if name in d.omitted or " ".join(group) in d.omitted:
                chosen.discard(i)
            elif (d.theorem or d.kind == "instance") and variables.intersection(domain) <= keys:
                chosen.add(i)
        result = " ".join(dict.fromkeys(" ".join(entries[i][3]) for i in sorted(chosen)))
        self._contexts[d.name] = result
        return result

    def head(self, owner, tokens):
        """Follow local parameterized aliases with a cycle and expansion bound."""
        seen = set()
        while tokens and len(seen) < 32 and len(tokens) <= 2048:
            parts = argument_groups(_strip(tokens))
            if not parts or not IDENT.fullmatch(parts[0][0]):
                break
            name = self.p.resolve(owner, parts[0][0])
            if not name or name in seen:
                break
            seen.add(name)
            target = self.p.decls[name]
            if owner.file == target.file and owner.line <= target.line:
                break
            if name in self.classes:
                return Head(name, tuple(" ".join(_strip(part)) for part in parts[1:]))
            if target.kind not in ("abbrev", "def") or any(
                m[0] in {"∧", "∨", "→", "->", "=", "↔"} for m in toplevel(target.body)
            ):
                break
            params = [n for n, k, _, _ in _binders(_header(target)) if k == "("]
            args = parts[1:]
            if len(args) < len(params):
                break
            env = dict(zip(params, args))
            tokens = []
            for word in TOKEN.findall(target.body):
                tokens.extend(env.get(word, [word]))
                if len(tokens) > 2048:
                    return None
            for arg in args[len(params) :]:
                tokens.extend(arg)
            owner = target
        return None

    def _registrations(self):
        for d in self.p.decls.values():
            if d.kind == "instance":
                mode = next((x for x in d.modifiers if x in ("local", "scoped")), "global")
                yield d, d, mode
            for attr, mode in _attributes(d.attributes):
                if attr == "class" and d.record:
                    self.classes.add(d.name)
                elif attr == "instance":
                    yield d, d, mode
        for module in self.p.modules.values():
            for site in module.attributes:
                block, _, names = site.signature.partition("]")
                for attr, mode in _attributes(block + "]"):
                    for word in IDENT.findall(names):
                        name = self.p.resolve(site, word)
                        if not name:
                            continue
                        d = self.p.decls[name]
                        if attr == "class" and d.record:
                            self.classes.add(name)
                        elif attr == "-instance":
                            self._disabled[name].append(site)
                        elif attr == "instance":
                            yield d, site, mode

    def _trust_problem(self, d):
        if d.name not in self._trust:
            self._trust[d.name] = any(
                part.kind == "axiom"
                or _UNSAFE.search(part.body)
                or _UNSAFE.search(part.attributes)
                or "unsafe" in part.modifiers
                for part in (self.p.decls[n] for n in self.p.cone(d.name, candidates=False))
            )
        return self._trust[d.name]

    def _candidate(self, d, site, mode):
        ty = d.type
        # An arrow or dependent function returning C still needs an argument.
        arrows = [m for m in toplevel(ty) if m[0] in ("→", "->", ",")]
        head = self.head(d, TOKEN.findall(ty[arrows[-1].end() :] if arrows else ty))
        if not head:
            return
        variables, requires, reasons, premises = set(), [], [], []
        args = set(" ".join(head.args).split())
        if arrows:
            reasons.append("additional_premise")
        if not d.body.strip() or self._trust_problem(d):
            reasons.append("unverified_body")
        for name, kind, domain, _ in _binders(self.p.section_context(d) + " " + _header(d)):
            if kind == "[":
                premises.append(" ".join(domain))
                dep = self.head(d, domain)
                if dep:
                    requires.append(dep)
                elif (
                    domain
                    and domain[0] in {"Fact", "Nonempty", "Inhabited"}
                    and (domain[0] == "Fact" or self.head(d, domain[1:]))
                ):
                    reasons.append("additional_premise")
            elif name in args:
                variables.add(name)
            else:
                premises.append(" ".join(domain))
                reasons.append("additional_premise")
        # Lean can introduce implicit lowercase parameters absent from a header.
        for arg in head.args:
            if re.fullmatch(SEG, arg) and arg[0].islower() and not self.p.resolve(d, arg):
                variables.add(arg)
        if re.fullmatch(r"\s*(?:by\s+)?(?:exact\s+)?inferInstance(?:As)?\b.*", d.body, re.S):
            reasons.append("forwarded_instance")
        fields = {f.name for _, f in self.p.record_fields(head.record)}
        if any(
            self.p.resolve(d, word.rpartition(".")[0]) == head.record
            and word.rpartition(".")[2] in fields
            for word in IDENT.findall(d.body)
            if "." in word
        ):
            reasons.append("forwarded_projection")
        self.by_class[head.record].append(
            Candidate(d, site, mode, head, variables, requires, sorted(set(reasons)), premises)
        )

    def build(self):
        registrations = list(self._registrations())
        for d, site, mode in registrations:
            self._candidate(d, site, mode)
        for d in self.p.decls.values():
            if not d.theorem:
                continue
            context = self.p.section_context(d)
            if "[" not in d.signature and "[" not in context:
                continue
            text = context + " " + _header(d)
            # A list literal in the conclusion is not a binder. Include explicit
            # leading universals in the result type as well as header binders.
            if d.type.startswith(("∀", "forall ")):
                comma = next((m.start() for m in toplevel(d.type) if m[0] == ","), None)
                if comma:
                    text += " " + d.type[:comma]
            rows = []
            for name, kind, domain, _ in _binders(text):
                if kind != "[" or not domain:
                    continue
                head = self.head(d, domain)
                if not head:
                    continue
                d.type_deps.add(head.record)
                row = self._resolve(d, head)
                row.update(
                    binder=name,
                    domain=" ".join(domain),
                    record=head.record,
                    projections=list(self._projections(d, head.record, name)),
                )
                rows.append(row)
            if rows:
                self.bindings[d.name] = rows

    def _resolve(self, root, goal):
        # Least fixed point. A cycle alone cannot seed a reachable construction.
        todo, seen, entries, excluded = deque([goal]), set(), [], []
        budget = _MAX_EDGES
        truncated = False
        while todo and not truncated:
            current = todo.popleft()
            if current in seen:
                continue
            if len(seen) >= _MAX_GOALS:
                truncated = True
                break
            seen.add(current)
            for candidate in self.by_class[current.record]:
                d, site = candidate.decl, candidate.site
                budget -= 1 + len(candidate.requires)
                if budget < 0:
                    truncated = True
                    break
                env = candidate.match(current)
                reason = candidate.unavailable(self.p, root)
                if env is None:
                    reason = "different_indices"
                if any(
                    a.file == root.file
                    and a.line < root.line
                    and a.scope == root.scope[: len(a.scope)]
                    and (a.file != site.file or a.line > site.line)
                    for a in self._disabled[d.name]
                ):
                    reason = "disabled"
                if reason:
                    if current == goal:
                        excluded.append(dict(name=d.name, file=d.file, line=d.line, reason=reason))
                    continue
                needed = [dep.substitute(env) for dep in candidate.requires]
                if None in needed:
                    truncated = True
                    break
                entries.append((current, candidate, needed))
                self.edges[root.name].add(d.name)
                todo.extend(need for need in needed if need not in seen)
        if truncated:
            self.p.diagnostics.append(f"Local instance search truncated for {root.name}")
        solved = set()
        while True:
            before = len(solved)
            for current, candidate, needed in entries:
                if not candidate.reasons and all(need in solved for need in needed):
                    solved.add(current)
            if before == len(solved):
                break
        rows = []
        for current, candidate, needed in entries:
            d, site = candidate.decl, candidate.site
            reasons = candidate.reasons.copy()
            if current in needed:
                reasons.append("circular")
            elif any(need not in solved for need in needed):
                reasons.append("unresolved_prerequisite")
            rows.append(
                dict(
                    name=d.name,
                    file=d.file,
                    line=d.line,
                    kind=d.kind,
                    record=current.record,
                    result=candidate.head.label(),
                    target=current.label(),
                    direct=current == goal,
                    premises=candidate.premises,
                    requires=[need.label() for need in needed],
                    reasons=reasons,
                    visibility=candidate.visibility,
                    origin="source_guess",
                    registration=dict(file=site.file, line=site.line),
                    digest=digest([d.source, self.p.section_context(d), site.signature]),
                )
            )
        status = "candidate" if goal in solved else "unknown" if truncated else "unlocated"
        return dict(
            target=goal.label(),
            status=status,
            candidates=rows,
            excluded=excluded,
            origin="source_guess",
        )

    def _projections(self, d, record, binder):
        step = _FORWARD.match(d.body.strip())
        if not step:
            return
        word = step[1]
        obj, dot, attr = word.rpartition(".")
        if not dot or (obj != binder and self.p.resolve(d, obj) != record):
            return
        for owner, field in self.p.record_fields(record):
            if (
                field.name == attr
                and field.type != "Prop"
                and (field.is_prop or owner.type == "Prop" or field.type == d.type)
            ):
                yield dict(
                    step=word,
                    field=attr,
                    field_owner=owner.name,
                    field_file=owner.file,
                    field_line=field.line,
                    field_type=" ".join(field.type.split()),
                    line=d.body_line + d.body.count("\n", 0, d.body.index(word)),
                )
                break
