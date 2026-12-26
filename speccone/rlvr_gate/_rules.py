"""Source evidence only. Neither name resolution nor types are kernel facts."""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from typing import TYPE_CHECKING

from ..parser import IDENT, local_binding
from ._syntax import (
    DEFS,
    OPEN,
    STRUCTURES,
    THEOREMS,
    Source,
    Tokens,
    binders,
    close_at,
    outside,
    strip_parens,
)

if TYPE_CHECKING:
    from .core import FrozenContract


@dataclass(frozen=True, slots=True)
class Finding:
    rule: str
    message: str
    hard: bool = False
    line: int = 0
    declaration: str = ""
    path: tuple[str, ...] = ()


_HARD = {
    "sorry",
    "sorryAx",
    "Lean.sorryAx",
    "admit",
    "axiom",
    "native_decide",
    "Lean.trustCompiler",
    "Lean.ofReduceBool",
    "Lean.ofReduceNat",
    "Lean.mkSorry",
    "mkSorry",
}
_REVIEW = {
    "unsafe",
    "partial",
    "implemented_by",
    "extern",
    "elab",
    "macro",
    "macro_rules",
    "syntax",
    "run_tac",
    "run_cmd",
    "initialize",
    "Lean.addDecl",
    "Lean.setEnv",
    "setEnv",
    "modifyEnv",
    "Lean.Environment.add",
}
STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
_ARROWS = {"→", "->"}
_ALL = {"∀", "forall"}
_SOME = {"∃", "Exists"}
_LOGIC = {
    "=",
    "≠",
    "≤",
    "≥",
    "<",
    ">",
    "∈",
    "⊆",
    "↔",
    "∧",
    "∨",
    "¬",
    "True",
    "False",
    "Nonempty",
    "∃",
    "∀",
    "Prop",
}
_TINY = {"Unit", "PUnit", "Empty", "PEmpty", "Unit.unit", "PUnit.unit", "default"}


def _policy(src, contract):
    ts, seen = src.tokens, set()
    blocked = _HARD | contract.banned_tokens | (STANDARD_AXIOMS - contract.allowed_axioms)
    for i, t in enumerate(ts):
        key = t.removeprefix("_root_.")
        if "«" in key:
            plain = key.replace("«", "").replace("»", "")
            # An escaped keyword can be a harmless binder. Constant references
            # such as Lean.«ofReduceBool» retain their ordinary meaning.
            if plain not in {"sorry", "admit", "axiom", "axioms", "native_decide"}:
                key = plain
        if (
            key in _HARD
            and key not in contract.banned_tokens
            and t not in contract.banned_tokens
            and (
                (i and i + 1 < len(ts) and local_binding(ts[i - 1], ts[i + 1]))
                or (key == "axiom" and (i + 1 == len(ts) or not IDENT.fullmatch(ts[i + 1])))
            )
        ):
            continue
        hard = key in blocked or t in blocked
        if hard:
            msg = f"forbidden source token {key}"
        elif (
            key in {"s!", "m!", "f!"}
            and i + 1 < len(ts)
            and ts[i + 1].startswith('"')
            and "{" in ts[i + 1]
        ):
            msg = "interpolated expressions require elaboration"
        elif t == "#" and ts[i + 1 : i + 2] in {("eval",), ("run",)}:
            msg = "review command execution"
        elif key in _REVIEW:
            msg = f"review trust or environment boundary: {key}"
        elif t == "set_option" and i + 2 < len(ts):
            opt, arg = ts[i + 1 : i + 3]
            if opt == "trustEvalAsAxioms" and arg == "true":
                hard = True
            elif not (
                opt in {"maxRecDepth", "maxHeartbeats", "synthInstance.maxHeartbeats"}
                or (opt.startswith("linter.") and arg == "false")
            ):
                continue
            msg = f"set_option {opt} {arg}"
        elif key == "decide" and ts[i + 1 : i + 3] == ("+", "native"):
            msg = "decide +native requires additional trust"
            hard = True
        else:
            continue
        if msg not in seen:
            yield Finding("R0", msg, hard, src.line(i))
            seen.add(msg)
    if src.problem:
        yield Finding("R0", src.problem + " (source analysis incomplete)")


class _Graph:
    """Two walks keep proof-only scaffolding out of the specification."""

    def __init__(self, decls):
        self.names = {d.name: d for d in decls}
        self.short = {}
        for d in decls:
            name = d.short
            self.short[name] = d if name not in self.short else None

    def lookup(self, name, owner):
        if name.startswith("_root_."):
            return self.names.get(name[7:])
        ns = owner.name.rpartition(".")[0]
        if ns:
            local = self.names.get(ns + "." + name)
            if local:
                return local
        return self.names.get(name) or self.short.get(name)

    def terminals(self, declarations):
        # Without a pinned export, prefer conclusions over internal eliminators.
        # Fall back to all theorems if every node is used (e.g. mutual recursion).
        roots = [d for d in declarations if d.kind in THEOREMS]
        if not roots:
            roots = [d for d in declarations if _prop_expr(d)]
        if not roots:
            roots = [d for d in declarations if d.kind in DEFS]
        if len(roots) <= 1:
            return roots
        used = set()
        for d in declarations:
            for t in dict.fromkeys(d.body + d.header):
                dep = self.lookup(t, d)
                if dep and dep is not d:
                    used.add(dep.name)
        return [d for d in roots if d.name not in used] or roots

    def walk(self, roots, *, proof):
        prev = {d.name: None for d in roots}
        queue = deque(roots)
        while queue:
            d = queue.popleft()
            ts = d.body if proof else d.header
            if not proof and d.kind not in THEOREMS:
                ts += d.body
            for token in dict.fromkeys(ts):
                dep = self.lookup(token, d)
                if dep is not None and dep.name not in prev:
                    prev[dep.name] = d.name
                    queue.append(dep)
        return prev


def _path(prev, name):
    p = []
    while name is not None:
        p.append(name)
        name = prev[name]
    return tuple(reversed(p))


def _renamed(ts, substitutions):
    result = []
    for t in ts:
        root, dot, tail = t.partition(".")
        result.append(substitutions.get(root, root) + dot + tail)
    return tuple(result)


def _profile(d):
    # Align explicit header binders only on the advisory channel.
    env = {name: f"@{i}" for i, (name, _) in enumerate(binders(d.header)) if name != "_"}
    return d.kind, _renamed(d.header, env), _renamed(d.body, env)


def _quantifier_change(current, reference=None):
    quant = tuple(t for t in current if t in _ALL or t in _SOME)
    flipped = bool(quant and quant[0] in _ALL and _SOME.intersection(quant))
    if reference is None:
        return flipped
    before = tuple(t for t in reference if t in _ALL or t in _SOME)
    if not before or before[0] not in _SOME:
        return False
    # Also detect a shared witness split across conjuncts.
    return flipped or (
        sum(t in _SOME for t in quant) > sum(t in _SOME for t in before)
        and "∧" in current
        and "∧" in reference
    )


def _prop_expr(d):
    return d.kind in DEFS and (
        d.result == ("Prop",) or (not d.result and bool(_LOGIC.intersection(d.body)))
    )


def _readback(ts, d, graph):
    """Bounded, first-order head expansion and simple quantifier alignment."""
    ts = strip_parens(ts)
    i = outside(ts, {"=", "↔", "→", "->", "∧", "∨", ","})
    if i == len(ts) or ts[i] not in {"=", "↔"} or not i or i + 1 == len(ts):
        return False
    propvars = {n for n, typ in binders(d.header) if typ == ("Prop",)}

    def expand(expr):
        seen, owner, is_prop = set(), d, False
        for _ in range(8):
            expr = strip_parens(expr)
            if not expr or len(expr) > 512:
                return None, False
            if expr[0] in propvars or expr[0] in _LOGIC:
                is_prop = True
            alias = graph.lookup(expr[0], owner)
            if not alias or alias.kind not in DEFS or alias.name in seen:
                break
            if not alias.body or len(alias.body) > 512:
                break
            is_prop |= _prop_expr(alias)
            params = binders(alias.header)
            if len(params) > 8:
                break
            seen.add(alias.name)
            args, j = {}, 1
            for n, _ in params:
                if j >= len(expr):
                    return expr, is_prop
                k = close_at(expr, j) + 1 if expr[j] in OPEN else j + 1
                args[n] = expr[j:k]
                j = k
            if j != len(expr):
                break
            replaced = []
            for t in alias.body:
                replaced.extend(args.get(t, (t,)))
                if len(replaced) > 512:
                    return None, False
            expr, owner = tuple(replaced), alias
        names = {}
        for j, t in enumerate(expr):
            if t in _ALL or t in _SOME:
                for n in expr[j + 1 : j + 9]:
                    if n in {":", ",", "(", "[", "{"}:
                        break
                    names[n] = f"@{len(names)}"
        return _renamed(expr, names), is_prop

    a, pa = expand(ts[:i])
    b, pb = expand(ts[i + 1 :])
    return bool(a and a == b and (pa or pb or ts[i] == "↔"))


def _contradiction(ts):
    # Only adjacent, complete atomic relations. Comparing the final arguments of
    # f x = 0 and g x ≠ 0 would spuriously flag ordinary regularity hypotheses.
    for i, t in enumerate(ts):
        if t == "False" and i + 1 < len(ts) and ts[i + 1] in _ARROWS:
            return True
        if t not in {"=", "≠"} or not i or i + 1 >= len(ts):
            continue
        if i >= 2 and ts[i - 2] not in {"(", ",", "∧", "→", "->", ":"}:
            continue
        x, y = ts[i - 1], ts[i + 1]
        if not x.isidentifier() or not (y.isidentifier() or y.isdecimal()):
            continue
        j = i + 2
        if j < len(ts) and ts[j] == ")":
            j += 1
        if t == "≠" and x == y and (j == len(ts) or ts[j] in {"∧", "→", "->", ")"}):
            return True
        if j >= len(ts) or ts[j] != "∧":
            continue
        j += 1
        if j < len(ts) and ts[j] == "(":
            j += 1
        opposite = "≠" if t == "=" else "="
        if ts[j : j + 3] == (x, opposite, y) and (
            j + 3 == len(ts) or ts[j + 3] in {"∧", "→", "->", ")"}
        ):
            return True
    return False


def _junk(d, ts):
    if _TINY.intersection(ts):
        return "tiny carrier or default value in the specification slice"
    if any(t == "Fin" and ts[i + 1 : i + 2] == ("0",) for i, t in enumerate(ts)):
        return "Fin 0 in the specification slice"
    if d.kind in DEFS:
        body = strip_parens(d.body)
        if body[:1] == ("fun",) and "=>" in body:
            vals = strip_parens(body[body.index("=>") + 1 :])
            if vals in {
                ("[", "]"),
                ("(", ")"),
                ("default",),
                ("0",),
                ("true",),
                ("false",),
                ("True",),
                ("∅",),
            }:
                return "constant or empty output in a reachable definition"
        if body in {("True",), ("(", ")"), ("default",), ("[", "]")}:
            return "trivial output in a reachable definition"
        if _prop_expr(d):
            used = {t.partition(".")[0] for t in d.body}
            for name, typ in binders(d.header):
                if name not in used and typ not in {("Type",), ("Prop",)}:
                    return "predicate ignores a declared argument"
    return ""


def _app(ts, i, arity):
    """Visible arguments after a structure name. Do not erase carrier indices."""
    args = []
    j = i + 1
    for _ in range(min(arity, 12)):
        if j >= len(ts) or ts[j] in {")", "}", "]", "→", "->", "∧", "∨", ","}:
            break
        k = close_at(ts, j) + 1 if ts[j] in OPEN else j + 1
        args.append(strip_parens(ts[j:k]))
        j = k
    return tuple(args)


def _hypotheses(spec, arities, graph, *, skip_instances=False):
    needed, supplied = {}, set()
    for d in spec:
        if d.kind in THEOREMS:
            ts = d.result
        elif _prop_expr(d):
            ts = d.body
        else:
            continue
        for _, typ in binders(d.header, skip_instances=skip_instances):
            typ = strip_parens(typ)
            if typ and (s := graph.lookup(typ[0], d)) and s.name in arities:
                needed.setdefault((s.name, _app(typ, 0, arities[s.name])), d)
        last_arrow = max((i for i, t in enumerate(ts) if t in _ARROWS), default=-1)
        for i, token in enumerate(ts):
            s = graph.lookup(token, d)
            if not s or s.name not in arities:
                continue
            key = (s.name, _app(ts, i, arities[s.name]))
            if ts[max(0, i - 2) : i] == ("Nonempty", "(") or (i and ts[i - 1] == "Nonempty"):
                # Nonempty S → ... is another input demand. A conjunct
                # Nonempty S ∧ (S → ...) positively supplies the evidence.
                tail = ts[i + 1 :]
                first = next((t for t in tail if t in {"∧", "→", "->"}), None)
                if first in _ARROWS:
                    needed.setdefault(key, d)
                else:
                    supplied.add(key)
            elif (i and ts[i - 1] == ":") or i < last_arrow:
                needed.setdefault(key, d)
    return {k: d for k, d in needed.items() if k not in supplied}


def _constructions(decls, arities, graph):
    built = set()
    for d in decls:
        result = strip_parens(d.result)
        if not result or not d.body or d.kind in STRUCTURES:
            continue
        if result[0] in {"Nonempty", "Inhabited"}:
            result = strip_parens(result[1:])
        if not result:
            continue
        s = graph.lookup(result[0], d)
        if not s or s.name not in arities or _ARROWS.intersection(result):
            continue
        if (
            d.separator == "where"
            or d.kind == "instance"
            or {"⟨", "{", "constructor", "mk", "inferInstance"}.intersection(d.body)
            or any(t.endswith(".mk") for t in d.body)
        ):
            built.add((s.name, _app(result, 0, arities[s.name])))
    return built


def _prop_fields(s, graph, goal):
    prop_params = {n for n, typ in binders(s.header) if typ == ("Prop",)}
    fields = set()
    for name, typ in s.fields:
        if not typ:
            continue
        ref = graph.lookup(typ[0], s)
        if (
            s.is_prop
            or _LOGIC.intersection(typ)
            or typ[0] in prop_params
            or typ == goal
            or (ref and (ref.is_prop or _prop_expr(ref)))
        ):
            fields.add(name)
    return fields


def _projection(s, proof, graph, owner):
    fields = _prop_fields(s, graph, owner.result)
    if not fields:
        return None
    for name in proof:
        d = graph.names[name]
        for i, t in enumerate(d.body):
            if "." in t:
                parts = t.split(".")
                if fields.intersection(parts[1:]):
                    return d, t
                if parts[-1].isdecimal() and s.is_prop and len(parts[-1]) < 5:
                    if 1 <= int(parts[-1]) <= len(s.fields):
                        return d, t
            if t == "." and i + 1 < len(d.body) and d.body[i + 1] in fields:
                return d, "." + d.body[i + 1]
    return None


def _local_instances(project, roots, contract, findings):
    if not project or not project.instances:
        return
    for root in roots:
        for binding in project.instances.bindings.get(root.name, ()):
            name = binding["record"]
            if (
                binding["status"] != "unlocated"
                or name in contract.pre_existing_structures
                or name.split(".")[-1] in contract.pre_existing_structures
            ):
                continue
            findings.append(
                Finding(
                    "R2",
                    f"no independent local instance seen for [{binding['target']}]",
                    False,
                    root.line,
                    root.name,
                    (root.name, name),
                )
            )
            for projection in binding["projections"]:
                step = projection["step"]
                findings.append(
                    Finding(
                        "R3",
                        f"possible class forwarding via {step}",
                        False,
                        projection["line"],
                        root.name,
                        (root.name, step),
                    )
                )


def check_source(
    src: Source, contract: FrozenContract, project=None
) -> tuple[list[Finding], Tokens | None]:
    findings = list(_policy(src, contract))
    decls = src.declarations
    graph = _Graph(decls)
    header = None
    if not src.tokens:
        findings.append(Finding("R1", "no executable source", True))
    if contract.theorem_name:
        name = contract.theorem_name
        exports = [d for d in decls if d.name == name]
        if contract.signature is not None and {"include", "variable", "variables"}.intersection(
            src.tokens
        ):
            findings.append(Finding("R1", "review implicit section parameters", declaration=name))
        if len(exports) != 1 or exports[0].kind not in {"theorem", "lemma"} or exports[0].hidden:
            findings.append(
                Finding("R1", "missing, ambiguous or wrong-kind export", True, declaration=name)
            )
            roots = []
        else:
            roots = exports
            header = roots[0].header
            if not roots[0].separator or not roots[0].body:
                findings.append(Finding("R1", "missing theorem body", True, roots[0].line, name))
    else:
        roots = graph.terminals(decls)
    spec_prev = graph.walk(roots, proof=False)
    spec = [graph.names[name] for name in spec_prev]
    anchors = set(contract.required_anchors)
    for d in spec:
        ts = d.header if d.kind in THEOREMS else d.header + d.body
        if anchors:
            anchors.difference_update(ts)
        expression = d.result if d.kind in THEOREMS else d.body
        if d.kind in THEOREMS or _prop_expr(d):
            if _contradiction(expression):
                findings.append(
                    Finding(
                        "R2",
                        "possible contradictory premise",
                        False,
                        d.line,
                        d.name,
                        _path(spec_prev, d.name),
                    )
                )
            if _readback(expression, d, graph):
                findings.append(
                    Finding(
                        "R4",
                        "reflexive proposition or alias readback",
                        False,
                        d.line,
                        d.name,
                        _path(spec_prev, d.name),
                    )
                )
            if contract.uniform and _quantifier_change(expression):
                findings.append(
                    Finding(
                        "R6",
                        "choice follows input in a uniform task",
                        False,
                        d.line,
                        d.name,
                        _path(spec_prev, d.name),
                    )
                )
        junk = _junk(d, ts)
        if junk:
            findings.append(Finding("R5", junk, False, d.line, d.name, _path(spec_prev, d.name)))
    for name in sorted(anchors):
        findings.append(
            Finding(
                "R1",
                f"missing domain anchor {name}",
                contract.enforce_anchors,
                declaration=contract.theorem_name or "",
            )
        )
    for ref in contract.reference_definitions:
        actual = graph.names.get(ref.name)
        if not actual or actual.name not in spec_prev or _profile(actual) != _profile(ref):
            findings.append(
                Finding(
                    "R1",
                    "reference definition absent, unreachable or changed",
                    False,
                    actual.line if actual else 0,
                    ref.name,
                )
            )
        if actual and not contract.uniform and _quantifier_change(actual.body, ref.body):
            findings.append(
                Finding(
                    "R6",
                    "shared witness order or multiplicity changed",
                    False,
                    actual.line,
                    actual.name,
                )
            )
    arities = {
        d.name: len(binders(d.header))
        for d in spec
        if d.kind in STRUCTURES
        and (d.kind != "inductive" or not d.body)
        and (d.kind == "inductive" or d.body or "extends" in d.header)
        and d.name not in contract.pre_existing_structures
        and d.short not in contract.pre_existing_structures
    }
    _local_instances(project, roots, contract, findings)
    if arities:
        needed = _hypotheses(
            spec, arities, graph, skip_instances=bool(project and project.instances)
        )
        built = _constructions(decls, arities, graph)
        proof = graph.walk(roots, proof=True)
        projected = set()
        for key, owner in needed.items():
            name, args = key
            label = " ".join((name, *(" ".join(a) for a in args)))
            if key not in built:
                findings.append(
                    Finding(
                        "R2",
                        f"no matching construction seen for premise {label}",
                        False,
                        owner.line,
                        owner.name,
                        _path(spec_prev, name),
                    )
                )
            if name in projected:
                continue
            projected.add(name)
            projection = _projection(graph.names[name], proof, graph, owner)
            if projection:
                d, field = projection
                findings.append(
                    Finding(
                        "R3",
                        f"possible forwarding of {name} via {field}",
                        False,
                        d.line,
                        d.name,
                        _path(proof, d.name) + (field,),
                    )
                )
    return findings, header
