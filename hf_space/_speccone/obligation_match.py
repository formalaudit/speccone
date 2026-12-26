"""Small, deliberately incomplete result slice for source-only repair candidates.

Only a projection of a concrete, indexed constructor on the returned path is
evidence. Unknown tactics, implicit applications and nontrivial conversions
leave no such path. This module does not elaborate terms.
"""

from __future__ import annotations

import re

from .canonical import digest
from .parser import IDENT, PAIRS, SEG, TOKEN


def tokens(text):
    return TOKEN.findall(text)


def argument_groups(ts):
    """Group balanced arguments while retaining their original spelling."""
    out = []
    i = 0
    while i < len(ts):
        j = i + 1
        if ts[i] in PAIRS:
            stack = [PAIRS[ts[i]]]
            while j < len(ts) and stack:
                token = ts[j]
                if token in PAIRS:
                    stack.append(PAIRS[token])
                elif token == stack[-1]:
                    stack.pop()
                j += 1
            if stack:
                return []
        out.append(ts[i:j])
        i = j
    return out


def binders(p, d):
    header = (
        p.section_context(d) + " " + d.signature.removesuffix(d.type).rstrip().removesuffix(":")
    )
    out = []
    props = set()
    header = re.sub(r"^\s*\.\{[^{}]*\}", "", header)
    for group in argument_groups(tokens(header)):
        if group[0] not in ("(", "{", "[", "⦃"):
            return None
        if group[0] == "[" and (len(group) < 3 or group[2] != ":"):
            # A nested lambda or type ascription need not name the instance.
            names = ["_"]
            domain = group[1:-1]
        elif ":" in group:
            colon = group.index(":")
            names = group[1:colon]
            domain = group[colon + 1 : -1]
        else:
            return None
        if not names or not domain or any(not IDENT.fullmatch(x) for x in names):
            return None
        ref = p.resolve(d, domain[0])
        record = ref if ref and p.decls[ref].record else None
        is_prop = (
            domain[0] in props
            or domain[0] in ("True", "False", "Fact", "Not")
            or (not ref and domain[0] in ("Integrable", "MeasureTheory.Integrable"))
            or (ref and p.decls[ref].type == "Prop")
            or any(
                op in domain
                for op in ("=", "≠", "≤", "≥", "<", ">", "↔", "∧", "∨", "¬", "∀", "∃", "∈", "⊆")
            )
            or domain == tokens(d.type)
        )
        if domain == ["Prop"]:
            props.update(names)
        for name in names:
            out.append(
                dict(
                    name=name,
                    kind=group[0],
                    domain=domain,
                    record=record,
                    proposition=bool(is_prop),
                    ref=ref,
                )
            )
    return out


def _subst(ts, env):
    result = []
    for t in ts:
        value = env.get(t)
        if isinstance(value, list):
            result.extend(value)
        else:
            result.append(t)
    return result


def statement(p, d):
    args = binders(p, d)

    # Keep declaration identities, including the definition behind a local
    # domain alias. Matching by printed short name alone is insufficient.
    def meaning(name):
        return digest({n: p.decls[n].statement for n in p.cone(name, semantic=True)})

    return dict(
        inputs=args, goal=tokens(d.type), definitions={n: meaning(n) for n in sorted(d.type_deps)}
    )


def _result(body):
    """Split straight-line local definitions from the final expression."""
    body = re.sub(r"^by\b", "", body.strip()).strip()
    locals_ = []
    while match := re.match(rf"(?:let|have)\s+({SEG})\s*(?::(?![=])([^;\n]+?))?\s*:=", body):
        tail = body[match.end() :].lstrip()
        cut = re.search(r"[;\n]", tail)
        if cut is None:
            return [], []
        locals_.append((match[1], tokens(tail[: cut.start()]), tokens(match[2] or "")))
        body = tail[cut.end() :].strip()
    return locals_, tokens(re.sub(r"^exact\s+", "", body))


def projection_path(p, root):
    """Backward slice through lets, saturated calls and field projections."""
    args = binders(p, p.decls[root])
    if args is None:
        return None
    budget = 256

    def visit(owner, ts, env, stack, expected=None):
        nonlocal budget
        budget -= 1
        if budget < 0 or not ts:
            return None
        groups = argument_groups(ts)
        if not groups:
            return None
        if len(groups) == 1 and ts[0] == "(":
            return visit(owner, ts[1:-1], env, stack, expected)
        if len(groups) == 3 and groups[1] == ["."] and len(groups[2]) == 1:
            obj = visit(owner, groups[0], env, stack)
            return project(obj, groups[2][0], stack)
        head = ts[0]
        if head in ("⟨", "{") or head.endswith(".mk"):
            if any(t in env and not isinstance(env[t], list) for t in expected or []):
                return None
            ty = _subst(expected or [], env)
            record = p.resolve(owner, ty[0]) if ty else None
            if not record or not p.decls[record].record:
                return None
            if head.endswith(".mk") and p.resolve(owner, head[:-3]) != record:
                return None
            if head in ("⟨", "{") and (len(groups) != 1 or len(ts) < 3):
                return None
            if head.endswith(".mk") and len(groups) == 1:
                return None
            record_hash = digest({n: p.decls[n].statement for n in p.cone(record, semantic=True)})
            return dict(
                record=record,
                record_hash=record_hash,
                producer=owner.name,
                indices=ty[1:],
                path=list(stack),
            )
        base, _, field = head.partition(".")
        if base in env:
            if len(groups) != 1:
                return None
            value = env[base]
            return project(value, field, stack) if field else value
        name = p.resolve(owner, head)
        if name and p.decls[name].record and len(groups) == 2:
            obj = visit(owner, groups[1], env, stack)
            if isinstance(obj, dict) and obj.get("record") == name:
                return project(obj, head.rpartition(".")[2], stack)
            return None
        if not name or name in stack:
            # A qualified projection may not be registered as a declaration.
            ty, sep, field = head.rpartition(".")
            if sep and len(groups) == 2 and (r := p.resolve(owner, ty)) and p.decls[r].record:
                obj = visit(owner, groups[1], env, stack)
                if isinstance(obj, dict) and obj.get("record") == r:
                    return project(obj, field, stack)
            return None
        callee = p.decls[name]
        params = binders(p, callee)
        if (
            params is None
            or len(params) != len(groups) - 1
            or any(b["kind"] != "(" for b in params)
        ):
            return None
        actuals = {}
        for b, term in zip(params, groups[1:]):
            v = visit(owner, term, env, stack)
            if v is None and len(term) == 1 and term[0].isdigit():
                v = term
            actuals[b["name"]] = v
        return run(callee, actuals, stack + (name,))

    def project(obj, field, stack):
        if not isinstance(obj, dict) or "field" in obj:
            return None
        if any(f.name == field for _, f in p.record_fields(obj["record"])):
            if "binder" in obj:
                return dict(obj, field=field, path=list(stack), result=obj["binder"] + "." + field)
            return dict(obj, field=field, consumer_path=list(stack))
        return None

    def run(d, env, stack):
        local, expr = _result(d.body)
        for key, rhs, ty in local:
            env[key] = visit(d, rhs, env, stack, ty)
        return visit(d, expr, env, stack, tokens(d.type))

    env = {
        b["name"]: (
            dict(record=b["record"], binder=b["name"], slot=i, indices=b["domain"][1:])
            if b["record"]
            else [b["name"]]
        )
        for i, b in enumerate(args)
    }
    result = run(p.decls[root], env, (root,))
    return result if isinstance(result, dict) and result.get("field") else None


def matches(old, new, record, fields, path):
    origin = old.get("result_projection")
    if (
        not path
        or not origin
        or "binder" not in origin
        or origin["record"] != record
        or origin["field"] != path["field"]
    ):
        return False
    if path["record"] != record or set(fields) != {path["field"]}:
        return False
    a, b = old["source_statement"], new["source_statement"]
    if a["inputs"] is None or b["inputs"] is None:
        return False
    if a["definitions"].get(record) != path["record_hash"]:
        return False
    target = [x for x in a["inputs"] if x["record"] == record]
    kept = [x for x in a["inputs"] if x["record"] != record]
    if len(target) != 1 or len(kept) != len(b["inputs"]):
        return False
    renaming = {}
    for x, y in zip(kept, b["inputs"]):
        if (x["kind"], x["ref"], _subst(x["domain"], renaming)) != (
            y["kind"],
            y["ref"],
            y["domain"],
        ):
            return False
        renaming[x["name"]] = [y["name"]]
    if _subst(target[0]["domain"][1:], renaming) != path["indices"]:
        return False
    if _subst(a["goal"], renaming) != b["goal"]:
        return False
    for n, h in a["definitions"].items():
        if n != record and b["definitions"].get(n) != h:
            return False
    return old.get("declared_scope") == new.get("declared_scope") and (
        old["document_role"] == new["document_role"] == "source_only"
        or old["quote"] == new["quote"]
    )


def kernel_result(ir, root, statement, path):
    """Check the *returned* projection by lazy beta/zeta reduction of the export.

    Unlike a may-flow event anywhere in a body, this slice follows only the
    result spine. A constructor's parameters must be the same root slots as
    the source indices. Stop at unsupported reductions.
    """
    from .export_ir import APP, BVAR, CONST, LAM, LET, MDATA, NAT, PROJ

    inputs = statement["inputs"]
    if not path or inputs is None or root not in ir.decls:
        return None
    term = ir.decls[root].value
    env = ()
    for pos, _ in enumerate(inputs):
        while term is not None and ir.tags[term] == MDATA:
            term = ir.a[term]
        if term is None or ir.tags[term] != LAM:
            return None
        env += ((None, pos),)
        term = ir.b[term]
    if term is None:
        return None
    fuel = 512

    def whnf(term, env, spine=()):
        nonlocal fuel
        while term is not None and fuel > 0:
            fuel -= 1
            tag = ir.tags[term]
            a, b = ir.a[term], ir.b[term]
            if tag == MDATA:
                term = a
            elif tag == APP:
                spine = ((b, env),) + spine
                term = a
            elif tag == BVAR:
                term, env = env[-1 - a]
                if term is None and not spine:
                    return "slot", env
            elif tag == LET:
                env += ((ir.extra[term]["value"], env),)
                term = b
            elif tag == LAM and spine:
                env += (spine[0],)
                term, spine = b, spine[1:]
            elif tag == PROJ and not spine:
                return "projection", (ir.names[b], ir.extra[term], term, (a, env))
            elif tag == NAT and not spine:
                return "literal", ir.extra[term]
            elif tag == CONST:
                name = ir.names[a]
                decl = ir.decls.get(name)
                if not decl or decl.unsafe or name in ir.frontier:
                    return "unknown", None
                if (
                    decl.kind == "ctor"
                    and decl.fields is not None
                    and len(spine) == decl.params + decl.fields
                ):
                    return "ctor", (decl, spine, term)
                if decl.kind not in ("thm", "def"):
                    break
                term, env = decl.value, ()
            else:
                break
        return "unknown", None

    tag, proof = whnf(term, env)
    if tag != "projection":
        return None
    record, idx, site, obj = proof
    if record != path["record"] or ir._named.get((record, idx)) != record + "." + path["field"]:
        return None
    tag, out = whnf(*obj)
    if "binder" in path:
        if tag == "slot" and out == path["slot"]:
            return dict(record=record, projection_expr=site, field=idx, slot=out)
        return None
    if tag != "ctor":
        return None
    d, args, ctor = out
    if d.induct != record or idx >= d.fields or len(path["indices"]) != d.params:
        return None
    positions = {arg["name"]: i for i, arg in enumerate(inputs)}
    for token, actual in zip(path["indices"], args):
        expected = ("slot", positions[token]) if token in positions else ("literal", token)
        if whnf(*actual) != expected:
            return None
    return dict(
        record=record,
        projection_expr=site,
        field=idx,
        constructor_expr=ctor,
        constructor=d.name,
        component_expr=args[d.params + idx][0],
    )
