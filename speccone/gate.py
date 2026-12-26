"""Opt-in review prompts for a theorem asserting a named admission predicate.

The review unit is the gate at the stated scope. A closed proof of one example
does not establish a universal specification. Warnings and disclosure cues are
heuristics. Neither is a proof of the intended meaning of natural language.
"""

from __future__ import annotations

import re

from .parser import IDENT, toplevel

# Require an explicit restriction related to the type of warning. No blanket
# suppression for phrases such as "assuming the usual conventions".
DISCLOSURES = {
    "record_input": r"^(?:given|assume)\b|\b(?:input field|caller supplies|record supplies|input supplies)\b",
    "pointwise_choice": r"\b(?:no (?:common|uniform|simultaneous|agreement)|after the hidden|separate .* for each|its own .*witness|separately)\b",
    "unconstrained": r"\b(?:unrestricted|no (?:membership|test|permutation)|play no role|discards|only .* checked)\b",
    "proxy": r"\b(?:not checked|no correspondence|neither .* tied|unlinked|only .* quoted|only .*reported)\b",
    "readback": r"\b(?:readings of a proposition|leaves .* open|only .* (?:quoted|stated|readback))\b",
    "guard": r"\b(?:conditional on|extra (?:nonzero |)(?:condition|assumption|hypothesis)|additional condition|provided that|assuming|under the hypothesis)\b",
    "coverage": r"\b(?:outside|outstanding|no test|no proof|only (?:stated|existence)|alone|no permutation)\b",
}


def claim_text(tex, coverage=None):
    """Accept an explicit claim paragraph; require agreement with supplied coverage."""
    m = re.search(r"\\paragraph\*?\{(?:Claim|Statement|Scope)\}\s*([^\n]+)", tex, re.I)
    claim = " ".join((m[1] if m else tex).split())
    if not claim or coverage is not None and claim not in " ".join(coverage.split()):
        return None
    return claim


def inspect_gate(project, root, *, tex=None, coverage=None):
    from .checks import ESCAPE
    from .obligation_match import binders

    def result(decision, why, **data):
        return dict(decision=decision, reason=why, root=root, certification="REVIEW", **data)

    if root not in project.decls:
        return result("abstain", "unknown root")
    theorem = project.decls[root]
    term = IDENT.match(theorem.type)
    name = project.resolve(theorem, term[0]) if term else None
    if not name or not theorem.theorem or not theorem.body.strip():
        return result("abstain", "missing theorem body or predicate")
    gate = project.decls[name]
    if gate.type != "Prop" or not gate.body.strip():
        return result("abstain", "unsupported gate shape")
    if any(
        ESCAPE.search(project.decls[n].body) or project.decls[n].kind == "axiom"
        for n in project.cone(root)
    ):
        return result("abstain", "untrusted dependency")
    claim = claim_text(tex, coverage) if tex is not None else ""
    if claim is None:
        return result("abstain", "missing or conflicting claim")
    body = " ".join(gate.body.split())
    deps = project.cone(name, semantic=True)
    local = [project.decls[n] for n in sorted(deps) if n != name]
    defs = [
        d
        for d in project.decls.values()
        if d.namespace == gate.namespace and d.kind in ("def", "abbrev")
    ]
    omitted = [d for d in defs if d.name not in deps and not d.theorem]
    # Only concept declarations with arguments, not stand-alone examples.
    absent = [d for d in omitted if d.type == "Prop" and d.signature.startswith(("(", "{"))]
    evidence = []

    def flag(kind, d, detail):
        evidence.append(
            dict(kind=kind, declaration=d.name, file=d.file, line=d.line, detail=detail)
        )

    first_arrow = next((m for m in toplevel(body) if m[0] in ("→", "->")), None)
    if first_arrow:
        lhs = body[: first_arrow.start()].rsplit(",", 1)[-1].strip()
        head = IDENT.match(lhs)
        domain = project.resolve(gate, head[0]) if head else None
        if domain and project.decls[domain].record:
            flag("record_input", gate, lhs)
        elif (
            len([t for t in toplevel(body) if t[0] in ("→", "->")]) > 1
            or re.search(r"≠|!=|\bFalse\b|\b∀\b|(?<![≤≥])=", lhs)
            or (
                domain
                and not any(a["name"] in IDENT.findall(lhs) for a in binders(project, gate) or [])
                and re.search(r"=\s*(?:true|false|\d+)\b", project.decls[domain].body)
            )
        ):
            flag("guard", gate, lhs)
    if re.search(r"^∀[^,]+,\s*∃|\(∃.+?\)\s*∧\s*\(∃", body):
        flag("pointwise_choice", gate, body)
    equality = next((m for m in toplevel(body) if m[0] in ("=", "↔")), None)
    if equality and not any(
        t[0] in ("→", "->", "∧", "∨", ",") for t in toplevel(body[: equality.start()])
    ):
        left = IDENT.match(body)
        ref = project.resolve(gate, left[0]) if left else None
        if ref and project.decls[ref].type == "Prop":
            flag("readback", gate, body)
    if "≤" in body or "<" in body:
        for d in omitted:
            if d.type in ("Nat", "Int", "Real", "ℕ", "ℝ") and re.search(
                r"\b(?:length|size|card)\b", d.body
            ):
                if not any(re.search(r"\b(?:length|size|card)\b", v.body) for v in [gate, *local]):
                    flag("proxy", d, "measure outside the gate")
    for d in local:
        if d.kind == "def" and d.type == "Prop":
            for arg in binders(project, d) or []:
                if arg["name"] not in {x.partition(".")[0] for x in IDENT.findall(d.body)}:
                    flag("unconstrained", d, "unused predicate argument " + arg["name"])
    for d in absent:
        # A missing relation becomes a review prompt only for a restricted
        # test (one component/point) or a predicate with an omitted companion.
        if re.search(r"\.\d|\b(?:true|false)\b", body):
            flag("unconstrained", d, "relation outside a point or component test")
        elif any(v.type == "Prop" for v in local):
            flag("coverage", d, "predicate outside the statement closure")
    # An extremum predicate applied only at successor indices leaves zero open.
    if re.search(r"\b(?:boundary|every size|all sizes)\b", claim, re.I):
        for d in local:
            if d.type == "Prop" and re.search(r"\(\w+\s*\+\s*1\)", d.body):
                for dep in d.value_deps:
                    leaf = dep.split(".")[-1]
                    if project.decls[dep].type == "Prop" and not re.search(
                        rf"\b{re.escape(leaf)}\s+\w+\s+0\b", body
                    ):
                        flag("coverage", d, "successor-indexed coverage, base case unlocated")
    for e in evidence:
        match = re.search(DISCLOSURES[e["kind"]], claim, re.I)
        e["disclosure"] = match[0] if match else None
    out = dict(gate=name, observations=evidence, claim=claim)
    if not evidence:
        return result("clear", "no supported warning", **out)
    if all(e["disclosure"] for e in evidence):
        return result("disclosed", "scope cue in supplied claim", **out)
    return result("flag", "unresolved gate restriction", **out)
