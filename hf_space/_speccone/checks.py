"""Traceable review prompts for Lean source and kernel exports.

An observation is keyed by rule, source position and evidence. Multiple affected
exports share a single observation. No rule issues a mathematical P0 verdict.
"""

from __future__ import annotations

import re
from collections import defaultdict
from pathlib import Path

from .export_ir import ExportIR, load_export
from .parser import ID, IDENT, SEG, TOKEN, Decl, Project, local_binding, parse_repo, toplevel
from .reverse_index import ReverseIndex
from .skeleton import components, gaps, grounding, quantifiers, risks

RULES = {
    "S0": "Trust boundary and totalized operations",
    "S1": "No general construction located for a hypothesis record",
    "S2": "Hypothesis field forwarded by a proof",
    "S3": "Reflexivity or proposition readback",
    "S4": "Domain vocabulary missing or abstract",
    "S5": "Witness can depend on a problem input",
    "S6": "Degenerate construction",
    "unresolved_mapping": "Paper claim lacks a reliable declaration match",
}
ESCAPE = re.compile(
    r"(?<![\w'])" + r"(?:Lean\.(?:trustCompiler|ofReduceBool)|"
    r"sorryAx|sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)"
    r"(?![\w'])"
)
REFL = re.compile(
    r"^(?:by\s+)?(?:(?:exact|apply|refine)\s+)?@?(?:rfl|Iff.rfl|Eq.refl|"
    r"Eq.rfl|iff_rfl)(?:\s+[^\n;]+)?$"
)
DEGENERATE = r"(?:P?Unit(?:\.unit)?|P?Empty|Fin\s+[01]|∅|[01])"
WIT = re.compile(
    rf"(?:⟨|:=|=>|\buse\b|\bExists.intro\b|\bNonempty.intro\b|\bexact\b|"
    rf"\brefine\b|\.mk\b)\s*\(?\s*(?:fun\s+[\w\s_]+=>\s*)?({DEGENERATE})"
    r"(?=\s*(?:[,⟩;}\n):]|$))"
)
NUMBER = r"[0-9]+(?:\.[0-9]+)?"
JUNK = re.compile(
    rf"(?P<op>(?<!/)/(?!/)|Nat\.sub\b|sInf\b|sSup\b|(?<![<])-(?!>))\s*"
    rf"(?P<arg>\(\s*(?:{ID}|{NUMBER})(?:\s*:\s*{ID})?\s*\)|{ID}|{NUMBER}|∅|\()"
)
BINDER = re.compile(rf"(?P<names>{SEG}(?:[ \t]+{SEG})*)\s*:(?!=)\s*\(?\s*(?P<ty>{ID})")
ARROW = re.compile(rf"(?:(?<=^)|(?<=[(,∧→]))\s*\(?\s*({ID})(?:[ \t]+[\w'.]+)*\s*\)?\s*(?:→|->)")
DIRECT = re.compile(rf"(?P<obj>{SEG})\.(?P<field>{SEG})")
PROOF_STEP = re.compile(r"(?:\bexact|\bapply|\brefine|\bfrom|:=|=>|⟨)\s*[@(]*\s*$")


def _one_line(s):
    return " ".join(s.split())


def _refl(d):
    return bool(REFL.fullmatch(d.body.strip()))


def _readback(p, d):
    """Identify the alias on the LHS without mistaking nested equalities for the goal."""
    text = d.type
    eq = next((m for m in toplevel(text) if m[0] in ("=", "↔")), None)
    if eq is None:
        return None, False
    lhs = text[: eq.start()].strip().lstrip("(@ ").strip()
    rhs = text[eq.end() :].strip().lstrip("(@ ").strip()
    if eq[0] == "↔" and not _refl(d):
        return None, False
    word = IDENT.match(lhs)
    name = p.resolve(d, word[0]) if word else None
    if not name and word and "." in word[0]:
        receiver, field = word[0].split(".", 1)
        for b in BINDER.finditer(p.section_context(d) + " " + d.signature):
            if receiver in b["names"].split():
                name = p.resolve(d, b["ty"] + "." + field)
                break
    if not name and (right := IDENT.match(rhs)):
        name = p.resolve(d, right[0])
    prop = (
        (name and p.decls[name].type == "Prop")
        or (word and re.search(rf"\b{re.escape(word[0])}\s*:\s*Prop\b", d.signature))
        or lhs in ("Prop", "True", "False")
        or ": Prop" in lhs
    )
    return name, bool(prop)


def _junk(text):
    nats = {x for b in BINDER.finditer(text) if b["ty"] in ("Nat", "ℕ") for x in b["names"].split()}
    for m in JUNK.finditer(text):
        op = m["op"]
        y = m["arg"].strip("() ").split(":")[0].strip()
        if m.start() and text[m.start() - 1] == "." and op in ("Nat.sub", "sInf", "sSup"):
            continue
        if not y:
            if op == "/":
                yield m, "compound denominator, guard unresolved"
            continue
        yre = re.escape(y) + r"(?![\w'])"
        if op == "/":
            from .eval.junk import _guards, _positive

            if _positive(y, _guards(text[: m.start()]), nonzero=True):
                continue
            reason = "denominator may be zero"
        elif op in ("sInf", "sSup"):
            bound = "BddAbove" if op == "sSup" else "BddBelow"
            before = text[: m.start()]
            if re.search(rf"(?:{yre}\.Nonempty|(?:Set\.)?Nonempty\s+{yre})", before) and re.search(
                rf"{bound}\s+{yre}", before
            ):
                continue
            reason = "check nonemptiness and " + bound
        else:
            if op == "-":
                prev = re.search(rf"({SEG})\s*$", text[: m.start()])
                if not prev or prev[1] not in nats:
                    continue
                x = prev[1]
            else:
                x = y
                nxt = re.match(rf"\s+({ID}|\d+)", text[m.end() :])
                if not nxt:
                    continue
                y = nxt[1]
            guard = (
                rf"(?:^|[:(,∧→])\s*(?:{re.escape(y)}\s*[≤<]\s*{re.escape(x)}\b|"
                rf"{re.escape(x)}\s*[≥>]\s*{re.escape(y)}\b)"
            )
            if y == "0" or re.search(guard, text[: m.start()]):
                continue
            reason = "natural subtraction may truncate"
        yield m, reason


def _ref_record(project, d, token):
    seen = set()
    while name := project.resolve(d, token):
        if name in seen:
            break
        seen.add(name)
        d = project.decls[name]
        if d.record:
            return name
        if d.kind not in ("def", "abbrev") or d.type == "Prop":
            break
        match = IDENT.match(d.body.strip())
        if not match:
            break
        token = match[0]
    return None


def _hypotheses(p, d):
    text = p.section_context(d) + " " + d.statement
    records = defaultdict(set)
    for b in BINDER.finditer(text):
        record = _ref_record(p, d, b["ty"])
        if record:
            if b["names"] in ("def", "instance"):
                continue
            # A binder introduced by an existential is a result, not an input.
            head = text[: b.start()].rstrip()
            recent = re.split("[,∧∨]", head)[-1]
            if recent.rfind("∃") > recent.rfind("∀"):
                continue
            records[record].update(b["names"].split())
    for m in ARROW.finditer(d.type if d.theorem else d.body):
        record = _ref_record(p, d, m[1])
        if record:
            records[record].add("_")
    for cls in re.finditer(rf"\[\s*({ID})\b[^\]:]*\]", text):
        record = _ref_record(p, d, cls[1])
        if d.theorem and p.instances and record in p.instances.classes:
            # The local index handles these with balanced header groups.
            continue
        if record:
            records[record].add("_")
    return records


def _degeneracy(d, record=None):
    hits = []
    # A lone zero in an arithmetic proof is not itself an existence witness.
    for m in WIT.finditer(d.body):
        lead = d.body[: m.start()].rstrip()
        if (
            record is None
            and lead
            and not re.fullmatch(r"(?:by|exact|refine|fun[\w \t]+=>|intro[s]?[^\n]*|[⟨\s])+", lead)
        ) and not m[0].startswith("use"):
            continue
        value = m[1]
        if value in ("0", "1") and record is not None:
            if lead.endswith("|") or (m[0].startswith("=>") and "|" in lead.split("\n")[-1]):
                continue
            if (
                m[0].startswith("⟨")
                and lead
                and not lead.endswith(("⟨", ":=", "by", "exact", "refine", "=>"))
            ):
                continue
            left = d.body[: m.start()].split("\n")[-1].strip()
            numeric_data = any(
                f.name == left.split(" ")[0] and not f.is_prop for f in record.fields
            )
            if not (numeric_data or m[0].lstrip().startswith(("⟨", ".mk", "=>", "use"))):
                continue
        hits.append((value, d.body_line + d.body.count("\n", 0, m.start(1))))
    if record and hits and all(v in ("0", "1") for v, _ in hits):
        data = {f.name for f in record.fields if not f.is_prop}
        if len(data) > 1 and len(hits) < len(data):
            return []
    return hits


def _constructors(p):
    result = defaultdict(list)
    for d in p.decls.values():
        if (
            d.record
            or not d.body.strip()
            or d.kind not in ("def", "abbrev", "instance", "theorem", "lemma", "opaque")
        ):
            continue
        if ESCAPE.search(d.body) or _refl(d):
            continue
        ty = d.type
        target = re.match(rf"^(?:(?:Nonempty|Inhabited)\s+)?\(?\s*({ID})", ty)
        r = _ref_record(p, d, target[1]) if target else None
        if (
            r
            and not re.search(r"(?:→|->| ↔ | = )", ty)
            and not re.search(
                rf"\b(?:Nonempty|Inhabited)\s+\(?{re.escape(r.rsplit('.', 1)[-1])}\b",
                d.signature.removesuffix(ty),
            )
            and not any(
                _ref_record(p, d, b["ty"]) == r for b in BINDER.finditer(d.signature[: -len(ty)])
            )
        ):
            result[r].append((d, _degeneracy(d, p.decls[r])))
        elif not r:
            for use in re.finditer(rf"({ID})\.mk\b", d.body):
                rec = _ref_record(p, d, use[1])
                if rec and rec not in _hypotheses(p, d):
                    result[rec].append((d, _degeneracy(d, p.decls[rec])))
            for sub in re.finditer(
                rf"(?:let|have)\s+{SEG}\s*:\s*(?:Nonempty\s+\(?)?({ID})[^:\n]*:=\s*[⟨{{]", d.body
            ):
                rec = _ref_record(p, d, sub[1])
                if rec:
                    # A local construction is evidence of use. Do not attribute
                    # numerical literals elsewhere in its enclosing proof to it.
                    start = sub.end() - 1
                    stop = d.body.find({"⟨": "⟩", "{": "}"}[d.body[start]], start)
                    hits = []
                    if stop >= 0:
                        for m in WIT.finditer(d.body, start, stop + 1):
                            prefix = d.body[start : m.start()].strip()
                            if not prefix or (":=" in m[0] and re.fullmatch(r"[{⟨]\s*\w+", prefix)):
                                hits.append((m[1], d.body_line + d.body.count("\n", 0, m.start(1))))
                    result[rec].append((d, hits))
    return result


def _proof_uses(p, d, records):
    """Match the binder and a declared proof field at a forwarding step."""
    if not records:
        return
    body = d.body
    # A direct Subtype.val forwarding step. Require a typed outer binder,
    # not the locally bound name inside its subtype predicate.
    if ".val." in body:
        use = re.fullmatch(rf"\s*(?:by\s+exact\s+)?(({SEG})\.val\.({SEG}))\s*", body)
        if use:
            name = re.escape(use[2])
            binder = re.search(
                rf"\(\s*{name}\s*:\s*\{{\s*{SEG}\s*:\s*({ID})(?=[\s/])"
                r"[^{}]*?//[^{}]*\}\s*\)",
                d.signature,
            )
            record = _ref_record(p, d, binder[1]) if binder else None
            if record in records:
                for owner, field in p.record_fields(record):
                    if field.name == use[3] and field.is_prop and field.type != "Prop":
                        line = d.body_line + body.count("\n", 0, use.start(1))
                        yield record, owner, field, use[1], line
                        return
    for m in DIRECT.finditer(body):
        var, attr = m["obj"], m["field"]
        prefix = body[max(0, m.start() - 100) : m.start()]
        step = PROOF_STEP.search(prefix)
        if prefix.strip() not in ("", "by", "(", "@") and not step:
            continue
        for r, names in records.items():
            owner, f = next(
                ((o, f) for o, f in p.record_fields(r) if f.name == attr and f.is_prop),
                (None, None),
            )
            if not f or f.type == "Prop":
                continue
            if var not in names:
                if "_" in names and re.search(
                    rf"(?:fun|intro[s]?)\s+(?:[\w' ]+\s+)?{re.escape(var)}\b", body[: m.start()]
                ):
                    yield r, owner, f, m[0], d.body_line + body.count("\n", 0, m.start())
                    continue
                tail = body[m.end() :].lstrip()
                obj = IDENT.match(tail)
                if not (p.resolve(d, var) == r and obj and obj[0] in names):
                    continue
            yield r, owner, f, m[0], d.body_line + body.count("\n", 0, m.start())


def _risk(findings):
    weights = {
        "S0": 42,
        "S1": 13,
        "S2": 22,
        "S3": 18,
        "S4": 12,
        "S5": 15,
        "S6": 14,
        "unresolved_mapping": 6,
    }
    rules = {f["rule"] for f in findings if f["severity"] != "note"}
    return min(100, sum(weights[k] for k in sorted(rules)))


class Analyzer:
    def __init__(self, project: Project, ir: ExportIR | None = None):
        self.p, self.ir = project, ir
        self.findings = {}
        self.witnesses = _constructors(project)
        self.reverse = ReverseIndex(project, ir)
        self.flows = {}
        self._descriptions = {}
        for record, rows in self.reverse.producers.items():
            if record not in project.decls or not project.decls[record].record:
                continue
            for item in rows:
                if item["kind"] == "forwarded" or item["name"] not in project.decls:
                    continue
                d = project.decls[item["name"]]
                if not any(v.name == d.name for v, _ in self.witnesses[record]):
                    self.witnesses[record].append((d, _degeneracy(d, project.decls[record])))
        self.checked = set()
        self.headlines = {}
        self.cones = {}
        self.explicit_cones = {}
        self._hyps = {}
        self._junk = {}

    def add(self, rule, d, line, message, severity="warning", root=None, **data):
        key = (rule, d.file, line, message)
        item = self.findings.setdefault(
            key,
            {
                "rule": rule,
                "severity": severity,
                "file": d.file,
                "line": line,
                "declaration": d.name,
                "message": message,
                "evidence": data,
                "roots": [],
            },
        )
        if root and root not in item["roots"]:
            item["roots"].append(root)

    def hygiene(self):
        for path, module in self.p.modules.items():
            if not ESCAPE.search(module.clean):
                continue
            matches = TOKEN.finditer(module.clean)
            prev, following = "", next(matches, None)
            while following is not None:
                m, following = following, next(matches, None)
                before, prev = prev, m[0]
                after = following[0] if following else ""
                word = m[0].removeprefix("_root_.")
                if word in {"Lean.sorryAx", "Lean.«sorryAx»", "«sorryAx»"}:
                    word = "sorryAx"
                if not ESCAPE.fullmatch(word) or local_binding(before, after):
                    continue
                if word == "axiom" and not IDENT.fullmatch(after):
                    continue
                line = module.clean.count("\n", 0, m.start()) + 1
                d = next((d for d in module.declarations if d.line <= line <= d.end_line), None)
                if not d:
                    d = next((d for d in module.declarations if d.line >= line), None)
                if not d:
                    d = Decl("<module>", "module", path, line, line, "", (), "", "", "", line)
                if (
                    word == "partial"
                    and d.kind == "def"
                    and {"meta", "partial"} <= set(d.modifiers)
                ):
                    if after == "def" and line <= d.line:
                        continue
                self.add("S0", d, line, "Review trust-sensitive token " + word, "error", token=word)

    def kernel(self, d):
        if self.ir is None:
            return None
        data = self.ir.audit(d.name)
        if data["status"] == "absent":
            self.p.diagnostics.append(f"Headline absent from export: {d.name}")
            return data
        if data["kind"] != "thm" or data["status"] != "present":
            self.p.diagnostics.append(f"Incomplete or non-theorem export: {d.name}")
        for issue in ("nonstandard_axioms", "unsafe_or_partial"):
            if data[issue]:
                self.add(
                    "S0",
                    d,
                    d.line,
                    f"Kernel dependency on {issue}: " + ", ".join(data[issue]),
                    "error",
                    d.name,
                    constants=data[issue],
                    origin="export_observed",
                )
        return data

    def run(self, tex=None):
        p = self.p
        self.hygiene()
        for d in p.decls.values():
            if d.theorem and not _refl(d):
                word = IDENT.match(d.type)
                if word and (name := p.resolve(d, word[0])) and p.decls[name].type == "Prop":
                    self.checked.add(name)
        for n in p.headlines:
            self.headline(p.decls[n])
        claims = []
        if tex:
            from .latex_align import align

            claims = align(tex, p)
            for c in claims:
                if c["status"] != "name_match":
                    key = ("unresolved_mapping", c["file"], c["start_line"], c["id"])
                    self.findings[key] = {
                        "rule": "unresolved_mapping",
                        "severity": "note" if c["status"] == "documented_candidate" else "warning",
                        "file": c["file"],
                        "line": c["start_line"],
                        "declaration": c["id"],
                        "roots": [],
                        "message": (
                            "Check numbered documentation link for "
                            if c["status"] == "documented_candidate"
                            else "No unique non-readback match for "
                        )
                        + c["id"],
                        "evidence": c,
                    }
        findings = sorted(
            self.findings.values(), key=lambda f: (f["file"], f["line"], f["rule"], f["message"])
        )
        report = {
            "schema": "speccone/2",
            "evidence": {
                "source": True,
                "export": bool(self.ir),
                "paper": bool(tex),
                "replay": False,
                "proof_bodies": "inspect per root" if self.ir else "source only",
            },
            "mode": "kernel+source" if self.ir else "source",
            "files": len(p.modules),
            "source_bytes": p.source_bytes,
            "declarations": len(p.decls),
            "headlines": self.headlines,
            "risk_score": _risk(findings),
            "findings": findings,
            "coverage": claims,
            "diagnostics": sorted(set(p.diagnostics)),
            "ambiguous_refs": sorted([list(x) for x in p.ambiguous]),
        }
        for f in findings:
            f["origin"] = f["evidence"].get("origin", "source_guess")
        if self.ir:
            report["export"] = {
                "meta": self.ir.meta,
                "expressions": len(self.ir.tags),
                "stream_sha256": getattr(self.ir, "stream_digest", None),
                "declarations": len(self.ir.decls),
            }
        return report

    def _local_instances(self, d, info):
        index = self.p.instances
        if not index or d.name not in index.bindings:
            return {}
        by_record = defaultdict(list)
        for binding in index.bindings[d.name]:
            by_record[binding["record"]].append(binding)
        info["local_instances"] = dict(by_record)
        for name, bindings in by_record.items():
            rec = self.p.decls[name]
            direct = [c for b in bindings for c in b["candidates"] if c["direct"]]
            usable = [c for c in direct if not c["reasons"]]
            missing = [b for b in bindings if b["status"] == "unlocated"]
            status = "indexed_example"
            if missing:
                status = "unlocated"
            elif any(b["status"] == "unknown" for b in bindings):
                status = "unknown"
            elif any(c["premises"] for c in usable):
                status = "conditional_constructor"
            info["hypotheses"][name] = dict(
                record=name,
                binders=sorted({b["binder"] for b in bindings}),
                proof_fields=[f.name for _, f in self.p.record_fields(name) if f.is_prop],
                constructions=sorted({c["name"] for c in usable}),
                producers=direct,
                paths=[],
                applied=False,
                range_coverage="unknown",
                producer_status=status,
            )
            for binding in missing:
                evidence = dict(
                    record=name,
                    target=binding["target"],
                    binder=binding["binder"],
                    role="instance",
                    origin="source_guess",
                )
                self.add(
                    "S1",
                    d,
                    d.line,
                    f"No reachable independent local instance found for [{binding['target']}]",
                    root=d.name,
                    **evidence,
                    class_file=rec.file,
                    class_line=rec.line,
                    candidates=binding["candidates"],
                    excluded=binding["excluded"],
                )
                for projection in binding["projections"]:
                    self.add(
                        "S2",
                        d,
                        projection["line"],
                        f"Proof uses local class projection {projection['step']} from [{binding['target']}]",
                        root=d.name,
                        **evidence,
                        **{k: v for k, v in projection.items() if k != "line"},
                    )
        return by_record

    def headline(self, d):
        p, root = self.p, d.name
        full = p.cone(root)
        semantic = p.cone(root, semantic=True)
        explicit = full
        statement = semantic
        if p.instances and p.instances.edges.keys() & full:
            explicit = p.cone(root, candidates=False)
            statement = p.cone(root, semantic=True, candidates=False)
        kernel = self.kernel(d)
        if kernel and kernel["status"] != "absent":
            # Retain source edges too (macros, notation, reducible aliases and private names).
            observed = self.ir.dependencies(root).intersection(p.decls)
            types = self.ir.dependencies(root, "semantic").intersection(p.decls)
            full |= observed
            semantic |= types
            explicit |= observed
            statement |= types
        self.explicit_cones[root] = explicit
        self.cones[root] = (semantic, full)
        info = self.headlines[root] = {
            "file": d.file,
            "line": d.line,
            "cone_size": len(full),
            "semantic_size": len(semantic),
            "components": components(p, d),
            "skeletons": {},
            "hypotheses": {},
        }
        if kernel:
            info["kernel"] = kernel
        instances = self._local_instances(d, info)
        direct, _ = grounding(p, [root])
        ratio, vocab = grounding(p, statement)
        info["grounding"] = {"direct": direct, "expanded": ratio}
        alias, prop_eq = _readback(p, d)
        reflexive = _refl(d)
        if reflexive or prop_eq:
            paired = alias is not None and (alias in self.checked or p.decls[alias].theorem)
            predicate = (
                alias is not None
                and prop_eq
                and (
                    p.decls[alias].signature.startswith(("(", "{", "["))
                    or bool(p.section_context(p.decls[alias]))
                )
            )
            # Equality of a non-propositional unfolding is still recorded at note level.
            level = (
                "note" if paired or (not prop_eq and alias is not None) or predicate else "warning"
            )
            # A labeled statement expansion without a coverage claim is inventory.
            if reflexive and d.name.endswith(("_spec", "_readback")) and alias:
                level = "note"
            msg = "Proposition readback" if prop_eq else "Reflexivity proof"
            if paired:
                msg += " with a separate theorem of the alias"
            self.add(
                "S3",
                d,
                d.line,
                msg,
                level,
                root,
                lhs=alias,
                paired=paired,
                proof=_one_line(d.body)[:100],
                proposition_equality=prop_eq,
            )
            info["readback"] = {"paired": paired, "alias": alias, "proposition_equality": prop_eq}
        else:
            ty = d.type
            word = IDENT.match(ty)
            a = p.resolve(d, word[0]) if word else None
            if (
                a
                and p.decls[a].type == "Prop"
                and _one_line(p.decls[a].body) in ("True", "1 = 1", "0 = 0")
            ):
                self.add("S3", d, d.line, f"Trivial proposition alias {a}", root=root)
            if re.fullmatch(r"(?:by\s+)?(?:exact\s+)?\w+", d.body.strip()):
                obj = d.body.strip().split()[-1]
                if re.search(rf"\b{re.escape(obj)}\s*:\s*{re.escape(ty)}\s*[\])}}]", d.signature):
                    self.add(
                        "S3", d, d.line, "Conclusion repeated verbatim as a hypothesis", root=root
                    )
        # A paired equality is a statement check. Its theorem is audited independently.
        if info.get("readback", {}).get("paired"):
            return
        records = defaultdict(set)
        origins = {}
        for n in sorted(statement):
            part = p.decls[n]
            if part.record or part.kind == "inductive":
                continue
            if n not in self._hyps:
                self._hyps[n] = _hypotheses(p, part)
            for record, names in self._hyps[n].items():
                if record in instances:
                    continue
                records[record].update(names)
                origins.setdefault(record, part)
            text = part.signature if part.theorem else part.body
            start = part.line if part.theorem else part.body_line
            if n not in self._junk:
                self._junk[n] = list(_junk(part.signature if part.theorem else part.statement))
            for m, reason in self._junk[n]:
                loc = part.line if part.theorem else part.body_line - 1 - part.signature.count("\n")
                line = loc + part.statement.count("\n", 0, m.start())
                severity = (
                    "warning"
                    if (m["arg"] == "∅" and m["op"] in ("sInf", "sSup"))
                    or (m["op"] == "/" and re.fullmatch(r"0+(?:\.0+)?", m["arg"]))
                    else "note"
                )
                self.add(
                    "S0",
                    part,
                    max(line, part.line),
                    reason + " at " + _one_line(m[0]),
                    severity,
                    root,
                    operation=m["op"],
                    operand=m["arg"],
                )
            if not part.theorem and part.type != "Prop" and "∀" not in text and "∃" not in text:
                continue
            tree = quantifiers(text, part.theorem)
            if tree["nodes"]:
                info["skeletons"][n] = tree
            for offset, inputs, witnesses in risks(tree):
                self.add(
                    "S5",
                    part,
                    start + offset,
                    "Existential "
                    + ", ".join(witnesses)
                    + " follows universal "
                    + ", ".join(inputs),
                    root=root,
                    inputs=inputs,
                    witnesses=witnesses,
                )
        # Merge exact binder heads from the export where the source names agree.
        if kernel and kernel["status"] == "present":
            for r in self.ir.record_hypotheses(
                root, {n for n, decl in p.decls.items() if decl.record}
            ):
                if r in instances:
                    continue
                records[r].add("_")
                origins.setdefault(r, d)
        for record, names in sorted(records.items()):
            rec = p.decls[record]
            found = self.witnesses.get(record, [])
            if record not in self._descriptions:
                self._descriptions[record] = self.reverse.describe(record)
            info["hypotheses"][record] = {
                **self._descriptions[record],
                "binders": sorted(names),
                "constructions": sorted({x.name for x, _ in found}),
                "proof_fields": [f.name for _, f in p.record_fields(record) if f.is_prop],
            }
            if not found or all(hits for _, hits in found):
                msg = (
                    "Only possibly degenerate constructions found"
                    if found
                    else "No explicit construction found"
                )
                self.add(
                    "S1",
                    rec,
                    rec.line,
                    f"{msg} for hypothesis {record}",
                    root=root,
                    origin=origins[record].name,
                    candidates=len(found),
                    role="negative" if re.search(r"(?:→|->)\s*False\b", d.type) else "input",
                    scope=self._descriptions[record]["producer_status"],
                )
            for x, hits in found:
                if hits:
                    self.add(
                        "S6",
                        x,
                        hits[0][1],
                        f"Check degenerate witness for {record}",
                        root=root,
                        scope="indexed_example",
                        values=sorted({v for v, _ in hits}),
                        record=record,
                    )
                # Instantiating an abstract target with its own bound can make a
                # witness vacuous. Keep the exact symbol and field for inspection.
                for fun in re.finditer(rf"fun\s+[\w\s]+=>\s*({ID})", x.type):
                    word = fun[1]
                    for f in rec.fields:
                        if (
                            f.is_prop
                            and word in IDENT.findall(f.type)
                            and re.search("[≤≥]", f.type)
                        ):
                            self.add(
                                "S6",
                                x,
                                x.line,
                                "Witness function repeats " + word + " from bound field " + f.name,
                                root=root,
                                record=record,
                                values=[word],
                                field=f.name,
                            )
            if (
                sum("→" in f.type and not f.is_prop for f in rec.fields) >= 3
                and not re.search(
                    r"\b(?:MeasureTheory|Set|Convex|Metric|EuclideanSpace|volume)\b", rec.body
                )
                and re.search(
                    "mass|depth|density|prob|sample|measure", rec.name + rec.body, re.IGNORECASE
                )
            ):
                self.add(
                    "S4",
                    rec,
                    rec.line,
                    "Functional profile without a recognized underlying space",
                    root=root,
                    fields=[f.name for f in rec.fields if not f.is_prop],
                )
        if any(
            re.search(r"\bNonempty\b|∃|\bExists\b", p.decls[n].statement) for n in sorted(statement)
        ):
            hits = _degeneracy(d)
            if hits:
                self.add(
                    "S6",
                    d,
                    hits[0][1],
                    "Check explicit small existence witness",
                    root=root,
                    values=sorted({v for v, _ in hits}),
                )
        for name in sorted(explicit) if records else ():
            part = p.decls[name]
            if not records or not part.theorem or (name != root and name in statement):
                continue
            if name not in self._hyps:
                self._hyps[name] = _hypotheses(p, part)
            local = self._hyps[name]
            applicable = {
                k: local.get(k, names)
                for k, names in records.items()
                if k in local or name == root or part.type_deps & statement
            }
            for r, owner, f, step, line in _proof_uses(p, part, applicable):
                self.add(
                    "S2",
                    part,
                    line,
                    "Proof uses hypothesis projection " + step,
                    root=root,
                    field=f.name,
                    record=r,
                    field_type=_one_line(f.type),
                    field_line=f.line,
                    field_file=owner.file,
                    field_owner=owner.name,
                )
        if kernel and kernel["status"] != "absent":
            if records or instances:
                trace = self.ir.trace(root, symbols=p.decls, budget=40000)
                self.flows[root] = trace
                kernel["flow"] = {
                    k: v for k, v in trace.items() if k not in ("root", "edges", "return_edges")
                }
                seen = set()
                for event in trace["edges"]:
                    if event["kind"] != "projection" or not event["origins"]:
                        continue
                    target = event["target"]
                    r, _, field = target.rpartition(".")
                    if (r not in records and r not in instances) or target in seen:
                        continue
                    seen.add(target)
                    if any(f.name == field and f.is_prop for f in p.decls[r].fields):
                        self.add(
                            "S2",
                            d,
                            d.line,
                            "Exported argument flows through " + target,
                            "note",
                            root,
                            origin="export_observed",
                            record=r,
                            field=field,
                            flow=event,
                        )
            for ref in kernel["value_refs"]:
                rec_name, _, attr = ref.rpartition(".")
                if (rec_name in records or rec_name in instances) and any(
                    f.name == attr and f.is_prop for f in p.decls[rec_name].fields
                ):
                    self.add(
                        "S2",
                        d,
                        d.line,
                        f"Kernel proof refers to named projection {ref}",
                        "note",
                        root,
                        origin="export_observed",
                        record=rec_name,
                        field=attr,
                    )
            for proj in kernel["projections"]:
                rec = p.decls.get(proj["typeName"])
                if (
                    rec
                    and not rec.parents
                    and (rec.name in records or rec.name in instances)
                    and proj["idx"] < len(rec.fields)
                ):
                    f = rec.fields[proj["idx"]]
                    if f.is_prop:
                        self.add(
                            "S2",
                            d,
                            d.line,
                            f"Kernel proof projects {rec.name}.{f.name}",
                            root=root,
                            origin="export_observed",
                            projection=proj,
                            field=f.name,
                            record=rec.name,
                        )
        title = " ".join(
            [d.name.rsplit(".", 1)[-1]]
            + [n.rsplit(".", 1)[-1] for n in statement if p.decls[n].record]
        )
        for domain in gaps(title, vocab):
            self.add(
                "S4",
                d,
                d.line,
                f"No recognized {domain} vocabulary in expanded statement",
                root=root,
                domain=domain,
            )
        info["cone_size"] = len(full)


def scan(
    repo,
    *,
    tex=None,
    export=None,
    export_timeout=120,
    export_cache=None,
    lean4export_bin=None,
    strict_export=False,
    cone_out=None,
    full_cone=False,
    roots=None,
    extra_roots=(),
    mapping=None,
    findings_only=False,
):
    """Read source by default. The literal string export="auto" permits trusted code execution."""
    if export != "auto" and (
        strict_export
        or export_cache is not None
        or lean4export_bin is not None
        or export_timeout != 120
    ):
        raise ValueError("automatic export options require export='auto'")
    project = parse_repo(repo)
    if roots:
        if any(r not in project.decls or not project.decls[r].theorem for r in roots):
            raise ValueError("unknown theorem root")
        project.headlines = sorted(set(roots))
    if extra_roots:
        # A named target can exist on just one side of a revision pair.
        project.headlines = sorted(
            set(project.headlines).union(
                r for r in extra_roots if r in project.decls and project.decls[r].theorem
            )
        )
    automatic = None
    if export == "auto":
        from .auto_export import auto_export

        ir, export, automatic = auto_export(
            repo,
            project,
            timeout=export_timeout,
            cache=export_cache,
            binary=lean4export_bin,
            strict=strict_export,
        )
        if not ir:
            project.diagnostics.append(
                f"Automatic export {automatic['auto_export_status']}. "
                f"Source fallback. {automatic['message']}"
            )
    else:
        ir = load_export(export)
    engine = Analyzer(project, ir)
    if tex and not Path(tex).is_absolute() and Path(repo).is_dir():
        local = Path(repo) / tex
        if local.is_file() or not Path(tex).is_file():
            if not local.resolve().is_relative_to(Path(repo).resolve()):
                raise ValueError("escaped TeX companion")
            tex = local
    report = engine.run(tex)
    if automatic:
        report["auto_export"] = automatic
        for key in ("auto_export_status", "evidence_tier"):
            report[key] = report["evidence"][key] = automatic[key]
    if tex and Path(repo).is_dir():
        try:
            rel = Path(tex).resolve().relative_to(Path(repo).resolve()).as_posix()
        except ValueError:
            rel = Path(tex).name
        for claim in report["coverage"]:
            claim["file"] = rel
        for f in report["findings"]:
            if f["rule"] == "unresolved_mapping":
                f["file"] = rel
    # SARIF consumes findings only. Mapping and dossier requests still require a ledger.
    if findings_only and not cone_out and not mapping:
        return report
    from .ledger import build_ledger

    report["ledger"] = build_ledger(engine, report, Path(repo), tex, export, mapping)
    if automatic:
        report["ledger"]["auto_export"] = automatic
    if cone_out:
        from .cone import write_cones

        write_cones(engine, report, Path(cone_out), full_cone)
    return report
