"""Binder scopes and source vocabulary used by the evidence-producing checks."""

from __future__ import annotations

import re

from .parser import BIND, CLOSE, IDENT, PAIRS, SEG, TOKEN, toplevel

INPUT = re.compile(r"^(?:[fAgK]|K0|objective|loss|input|instance|problem|oracle|matrix|body|data)$")
WITNESS = re.compile(
    r"^(?:w|W|alg(?:orithm)?s?|strat(?:egy)?|policy|xSeq|seq|net|weights?|"
    r"probes?|queries|method|schedule|procedure|solver|learner|selector)\d*['₀-₉]*$",
    re.IGNORECASE,
)
QUANT = {"∀": "∀", "∃": "∃", "forall": "∀", "exists": "∃", "Exists": "∃"}


def _binder_groups(tokens):
    depth = 0
    names, group = [], []
    typed = False
    for tok in tokens:
        if tok in PAIRS:
            if depth == 0 and not typed:
                group = []
            depth += 1
        elif tok in CLOSE:
            depth -= 1
            if depth == 0 and group:
                if tok != "]" or typed:
                    names.extend(group)
                group = []
                typed = False
        elif depth <= 1 and tok in (":", "∈", "∉", "≤", "≥", ">", "<", "≠", "⊆"):
            typed = True
        elif not typed and depth <= 1 and IDENT.fullmatch(tok):
            (group if depth else names).append(tok)
    return [x for x in names if x != "_"]


def quantifiers(text: str, signature=False) -> dict:
    """Forest encoded by parent indexes. 'may_depend_on' denotes scope, not data flow."""
    nodes = []
    active = []
    if signature:
        colon = next((m for m in toplevel(text) if m[0] == ":"), None)
        if colon:
            names = [n for group in BIND.findall(text[: colon.start()]) for n in group.split()]
            if names:
                nodes.append(
                    {
                        "kind": "∀",
                        "names": names,
                        "parent": None,
                        "may_depend_on": [],
                        "line_offset": 0,
                    }
                )
                active.append((-1, 0))
            text = "\n" * text[: colon.end()].count("\n") + text[colon.end() :]
    toks = list(TOKEN.finditer(text))
    depth = 0
    for i, match in enumerate(toks):
        tok = match[0]
        if tok in PAIRS:
            depth += 1
        elif tok in CLOSE:
            depth -= 1
            while active and active[-1][0] > depth:
                active.pop()
        elif tok in QUANT:
            subdepth, params = 0, []
            for j in range(i + 1, len(toks)):
                t = toks[j][0]
                if subdepth == 0 and (t in CLOSE or t in (",", "=>", "∧", "∨")):
                    break
                subdepth += int(t in PAIRS) - int(t in CLOSE)
                params.append(t)
            else:
                continue
            if t not in (",", "=>"):
                continue
            if tok == "Exists" and (not params or "fun" not in params):
                continue
            if tok == "Exists":
                params = params[params.index("fun") + 1 :]
            names = _binder_groups(params)
            if not names:
                continue
            deps = [
                n
                for _, k in active
                if nodes[k]["kind"] == "∀"
                for n in nodes[k]["names"]
                if n not in names
            ]
            sort_binder = bool(re.search(r":\s*(?:Type|Sort)\b", " ".join(params)))
            nodes.append(
                {
                    "kind": QUANT[tok],
                    "names": names,
                    "sort_binder": sort_binder,
                    "parent": active[-1][1] if active else None,
                    "may_depend_on": deps if QUANT[tok] == "∃" else [],
                    "line_offset": text.count("\n", 0, match.start()),
                }
            )
            active.append((depth, len(nodes) - 1))
    for i, node in enumerate(nodes):
        parent = node["parent"]
        path = nodes[parent]["scope_path"] if parent is not None else []
        node["scope_path"] = path + [i]
        node["binder_ids"] = [".".join(map(str, (*path, i, j))) for j in range(len(node["names"]))]
    return {
        "pattern": " ".join(n["kind"] + " " + " ".join(n["names"]) for n in nodes),
        "nodes": nodes,
    }


def risks(tree):
    for node in tree["nodes"]:
        if node["kind"] == "∃" and not node.get("sort_binder"):
            inputs = list(dict.fromkeys(n for n in node["may_depend_on"] if INPUT.fullmatch(n)))
            witnesses = [n for n in node["names"] if WITNESS.fullmatch(n)]
            if inputs and witnesses:
                yield node["line_offset"], inputs, witnesses


# Small explicit vocabulary. Unknown identifiers are never assigned to Mathlib by default.
CANONICAL = {
    "Nat",
    "Int",
    "Rat",
    "Real",
    "Complex",
    "Bool",
    "String",
    "Array",
    "List",
    "Fin",
    "Finset",
    "Fintype",
    "Set",
    "Multiset",
    "Matrix",
    "Vector",
    "Submodule",
    "Function",
    "Equiv",
    "Prod",
    "Sum",
    "Option",
    "Sigma",
    "Subtype",
    "PUnit",
    "Unit",
    "Empty",
    "PEmpty",
    "Inhabited",
    "DecidableEq",
    "Fact",
    "Index",
    "Algebra",
    "Field",
    "Ring",
    "Group",
    "Module",
    "AddCommGroup",
    "CommRing",
    "NormedSpace",
    "NormedAddCommGroup",
    "LinearMap",
    "ContinuousLinearMap",
    "EuclideanSpace",
    "Metric",
    "MeasureTheory",
    "MeasurableSpace",
    "Measure",
    "volume",
    "IsCompact",
    "IsOpen",
    "IsClosed",
    "Convex",
    "ConvexOn",
    "convexHull",
    "interior",
    "closure",
    "Continuous",
    "Differentiable",
    "ContDiff",
    "HasDerivAt",
    "Integrable",
    "Filter",
    "Topology",
    "IsAlgClosed",
    "Polynomial",
    "MvPolynomial",
    "SimpleGraph",
    "FieldExtension",
    "Finite",
    "Derivation",
    "IsDomain",
    "CharP",
    "ZMod",
    "IsPrime",
    "BddAbove",
    "BddBelow",
    "sSup",
    "sInf",
    "Cardinal",
    "ENNReal",
    "LinearOrder",
    "AddMonoid",
    "HasSum",
    "ProbabilityTheory",
    "Order",
    "Min",
    "Max",
    "max",
    "min",
    "id",
    "ℕ",
    "ℝ",
    "ℂ",
    "ℤ",
    "ℚ",
}
LOGICAL = {
    "by",
    "fun",
    "let",
    "in",
    "if",
    "then",
    "else",
    "do",
    "match",
    "with",
    "where",
    "Prop",
    "Sort",
    "Type",
    "forall",
    "exists",
    "True",
    "False",
    "Nonempty",
    "And",
    "Or",
    "Not",
    "Eq",
    "Iff",
    "Exists",
    "Decidable",
    "Classical",
    "rfl",
    "have",
    "show",
    "from",
    "return",
    "_",
    "funext",
    "propext",
    "inferInstance",
}
DOMAIN = {
    "convex geometry": (
        r"convex|geometric|billiard|curvature|euclidean|volume|convexbody",
        (
            r"^(?:Convex\w*|convexHull|MeasureTheory|EuclideanSpace|Metric|IsCompact|volume|"
            r"NormedSpace|IsOpen|interior|ContDiff|HasDerivAt|ContinuousLinearMap)$"
        ),
    ),
    "oracle complexity": (
        (
            r"oracle|querycomplexity|algorithm|complexity|strategy|querybound|width.*(?:regime|complexity)|"
            r"parallelwidth|wide.*cut|samplecomplexity|(?:lower|upper)profile"
        ),
        (
            r"(?:Oracle|Query|Algorithm|Transcript|Strategy|DecisionTree|Turing|Circuit|"
            r"Protocol|Machine|ProbeModel|Reply|Replies|Sampler)"
        ),
    ),
}


def grounding(project, names):
    canonical, local, unknown, identifiers = set(), set(), set(), set()
    for name in sorted(names):
        d = project.decls[name]
        text = project.section_context(d) + " " + d.statement
        # Discard simple syntactic decorations before scoring vocabulary.
        text = re.sub(r"\b([\w.]+)\s*=\s*\1\b", "True", text)
        text = re.sub(r"(?<!\w)0\s*[*•]\s*(?:\([^()]*\)|[\w.]+)", "0", text)
        for m in list(re.finditer(r"\blet\s+(\w+)\s*(?::[^:=]+)?\s*:=\s*[^;\n]+[;\n]", text))[::-1]:
            if not re.search(r"\b" + re.escape(m[1]) + r"\b", text[m.end() :]):
                text = text[: m.start()] + text[m.end() :]
        bound = {n for group in BIND.findall(text) for n in group.split()}
        bound.update(f.name for f in d.fields)
        simple = re.findall(rf"[∀∃]\s*({SEG}(?:[ \t]+{SEG})*)", text)
        bound.update(n for group in simple for n in group.split())
        for word in set(IDENT.findall(text)):
            head = word.split(".")[0]
            if head in LOGICAL or head in bound:
                continue
            hit = project.resolve(d, word)
            identifiers.add(head)
            if hit:
                local.add(hit)
            elif head in CANONICAL or head in ("Mathlib", "Std", "Init"):
                canonical.add(word)
            else:
                unknown.add(word)
    known = len(canonical) + len(local)
    return {
        "canonical": sorted(canonical),
        "local": sorted(local),
        "unknown": sorted(unknown),
        "canonical_fraction_of_classified": round(len(canonical) / known, 4) if known else None,
        "canonical_fraction_of_all": round(len(canonical) / (known + len(unknown)), 4)
        if known + len(unknown)
        else None,
    }, identifiers


def gaps(title, vocab):
    for domain, (trigger, need) in DOMAIN.items():
        if re.search(trigger, title, re.IGNORECASE) and not any(re.search(need, s) for s in vocab):
            yield domain


def components(project, decl):
    """Inventory top-level conjuncts only, keeping quantifiers over a conjunction intact."""
    text = decl.type
    owner = decl
    visited = set()
    while IDENT.fullmatch(text.strip()):
        ref = project.resolve(owner, text.strip())
        if not ref or ref in visited or project.decls[ref].type != "Prop":
            break
        visited.add(ref)
        owner = project.decls[ref]
        text = owner.body.strip()
    boundaries = []
    for m in toplevel(text):
        if m[0] in {"→", "->", "↔", "∀", "∃", "fun", "let", "forall", "exists", "∨"}:
            break
        if m[0] == "∧":
            boundaries.append(m.start())
    parts = []
    for i, (a, b) in enumerate(zip([-1] + boundaries, boundaries + [len(text)])):
        clause = text[a + 1 : b].strip()
        if clause.startswith("(") and clause.endswith(")"):
            clause = clause[1:-1].strip()
        inputs = []
        # Include inferred definitions used as a top-level implication premise.
        # A comma starts a new body under a binder. Do not split its shared witness.
        start = 0
        for m in toplevel(clause):
            if m[0] in (",", "→", "->"):
                premise = clause[start : m.start()].strip()
                start = m.end()
                if m[0] == ",":
                    continue
                head = IDENT.match(premise)
                if head:
                    name = project.resolve(owner, head[0])
                    if name and (
                        project.decls[name].type == "Prop"
                        or (
                            project.decls[name].kind in ("def", "abbrev")
                            and not project.decls[name].type
                        )
                    ):
                        inputs.append(name)
                    elif IDENT.fullmatch(premise) and premise not in (
                        "Nat",
                        "True",
                        "False",
                        "Prop",
                        "Type",
                    ):
                        inputs.append(premise)
        for group in re.finditer(
            rf"[({{]\s*{SEG}\s*:\s*({SEG}(?:\.{SEG})*)", decl.signature.removesuffix(decl.type)
        ):
            name = project.resolve(decl, group[1])
            if name and project.decls[name].type == "Prop":
                inputs.append(name)
        inputs = list(dict.fromkeys(inputs))
        parts.append(
            dict(
                position=i, owner=owner.name, statement=clause, inputs=inputs, origin="source_guess"
            )
        )
    return parts
