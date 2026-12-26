"""Source-level guard-aware baseline. Only scan propositions and their definitions."""

from __future__ import annotations

import re

from ..parser import mask

ATOM = r"(?:[\w.']+|\([^()\n]{1,160}\))"
OP = re.compile(
    rf"(?P<div>(?<!/)/(?!/))\s*(?P<den>{ATOM})|"
    rf"\bNat\.sub\s+(?P<a>{ATOM})\s+(?P<b>{ATOM})|"
    rf"(?P<x>{ATOM})\s*-(?!>)\s*(?P<y>{ATOM})|"
    rf"\bFin\s+(?P<fin>{ATOM})|\b(?P<ext>sSup|sInf)\s+(?P<s>{ATOM})"
)
BINDING = re.compile(r"(?:^|[([{,∀∃])\s*([\w' ]+)\s*:\s*(Nat|ℕ|Int|ℤ|ℝ|Real|ℚ|Rat)\b")
BINDER = re.compile(r"[\[(\{]([^(){}\[\]]+)[\])\}]")


def _name(s):
    return re.sub(r"\s+", "", s.strip(" ()").split(":")[0])


def _matches(cond, pattern):
    return re.search(r"(?<![\w'])" + pattern + r"(?![\w'])", cond) is not None


def _positive(name, cond, *, nonzero=False):
    if re.fullmatch(r"[0-9]+(?:\.[0-9]+)?", name):
        return bool(name.strip("0."))
    if name.startswith("Nat.succ") or name.startswith("Real.exp"):
        return True
    x = re.escape(name)
    checks = [
        rf"0<{x}",
        rf"{x}>0",
        rf"1≤{x}",
        rf"{x}≥1",
        rf"Pos(?:itive)?{x}",
        rf"Nat\.succ{x}",
        rf"{x}\.Pos",
    ]
    if nonzero:
        checks += [rf"0≠{x}", rf"{x}≠0", rf"NeZero{x}", rf"{x}<0", rf"0>{x}"]
    return any(_matches(cond, p) for p in checks)


def _guards(before):
    """Use binders, implication antecedents, and the active arm of simple conditionals."""
    # Do not promote a comparison in another goal, a disjunction, or the consequent.
    before = before.replace("->", "→").replace("!=", "≠").replace("<=", "≤").replace(">=", "≥")
    pieces = []
    for m in re.finditer(r"\[\s*(?:\w+\s*:\s*)?Fact\s*\(([^()∨↔→]+)\)\s*\]", before):
        pieces.append(m[1])
    for m in BINDER.finditer(before):
        field = m[1]
        if ":" in field or field.strip().startswith(("NeZero ", "Pos ")):
            field = field.split(":", 1)[-1]
            if not re.search("[∨→↔]", field):
                pieces.append(field)
    for m in re.finditer(r"(?:^|[:,(→])\s*([^:()→,]+?)\s*→", before):
        if not re.search("[∨↔]", m[1]):
            pieces.append(m[1])
    # A closed parenthesized conditional cannot guard an adjacent subexpression.
    branch = before.rsplit("if ", 1)
    if len(branch) == 2 and " then" in branch[1]:
        condition, tail = branch[1].split(" then", 1)
        condition = condition.split(":", 1)[-1]
        depth = 0
        for token in tail:
            depth += (token == "(") - (token == ")")
            if depth < 0:
                break
        if depth < 0:
            pass
        elif "else" in tail:
            eq = re.fullmatch(r"\s*(\w+)\s*=\s*0\s*", condition)
            if eq:
                pieces.append(eq[1] + "≠0")
        elif "∨" not in condition:
            pieces.append(condition)
    return "|".join(re.sub(r"\s+", "", v) for v in pieces)


def _ordered(a, b, cond):
    if a == b or b == "0":
        return True
    if a.isdecimal() and b.isdecimal():
        return int(a) >= int(b)
    if b == "1" and _positive(a, cond, nonzero=True):
        return True
    return _matches(cond, re.escape(b) + "[≤<]" + re.escape(a)) or _matches(
        cond, re.escape(a) + "[≥>]" + re.escape(b)
    )


def lint(text):
    text = mask(text)
    types = {n: ty for names, ty in BINDING.findall(text) for n in names.split()}
    findings = []
    for m in OP.finditer(text):
        guards = _guards(text[: m.start()])
        if m["div"]:
            y = _name(m["den"])
            if _positive(y, guards, nonzero=True) or (
                y.endswith("+1") and types.get(y[:-2]) in {"Nat", "ℕ"}
            ):
                continue
            rule = "division-by-zero" if re.fullmatch(r"0+(?:\.0+)?", y) else "missing-NeZero"
        elif m["fin"]:
            size = _name(m["fin"])
            if _positive(size, guards, nonzero=True) or size.endswith("+1"):
                continue
            rule = "empty-Fin" if size == "0" else "missing-Pos"
        elif m["ext"]:
            s = re.escape(_name(m["s"]))
            bound = "BddAbove" if m["ext"] == "sSup" else "BddBelow"
            if _matches(guards, bound + s) and (
                _matches(guards, s + r"\.Nonempty") or _matches(guards, r"(?:Set\.)?Nonempty" + s)
            ):
                continue
            rule = "unguarded-" + m["ext"]
        else:
            x, y = _name(m["a"] or m["x"]), _name(m["b"] or m["y"])
            typed = [types.get(t) for t in (x, y) if t in types]
            if not m["a"] and not (
                ": Nat" in m[0]
                or ": ℕ" in m[0]
                or (typed and all(t in ("Nat", "ℕ") for t in typed))
                or (
                    not typed
                    and x.isdecimal()
                    and y.isdecimal()
                    and not re.search(r":\s*(ℝ|ℤ|ℚ|Real|Int|Rat)\b", text)
                )
            ):
                continue
            if _ordered(x, y, guards):
                continue
            rule = "truncated-Nat.sub"
        findings.append(dict(rule=rule, expression=m[0], offset=text.count("\n", 0, m.start())))
    return findings


def run(project, root):
    hits = []
    for name in sorted(project.cone(root, semantic=True)):
        decl = project.decls[name]
        text = project.section_context(decl) + "\n" + decl.statement
        for hit in lint(text):
            hits.append(
                dict(
                    hit,
                    declaration=name,
                    file=decl.file,
                    line=decl.line + max(0, hit["offset"] - 1),
                )
            )
    return hits
