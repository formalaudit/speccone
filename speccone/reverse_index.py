"""Whole-project producer and use index. A candidate does not certify a range."""

from __future__ import annotations

import re
from collections import defaultdict

from .export_ir import APP, CONST, FORALL, LET, MDATA
from .parser import ID, SEG

RETURN = re.compile(
    rf"^(?:(?P<w>Nonempty|Inhabited|Exists|Subtype)\s+|(?P<sub>\{{|∃)\s*{SEG}\s*:\s*)?\(?\s*(?P<t>{ID})"
)
LOCAL = re.compile(rf"(?:let|have)\s+{SEG}\s*:\s*(?:(?:Nonempty|Inhabited)\s+\(?)?({ID})[^:\n]*:=")
FIELD = re.compile(rf"({ID})\.mk\b")
BINDER = re.compile(rf"(?:^|[({{\[∀])\s*{SEG}(?:[ \t]+{SEG})*\s*:\s*\(?({ID})")


def single(text):
    return " ".join(text.split())


class ReverseIndex:
    def __init__(self, project=None, ir=None):
        self.project = project
        self.producers = defaultdict(list)
        self.consumers = defaultdict(set)
        self.calls = defaultdict(set)
        self.sites = defaultdict(list)
        self.constructors = {}
        self.instances = set()
        self.frontier = set()
        if project:
            self._source(project)
        if ir:
            self._export(ir)

    def _put(self, record, name, kind, result, premises, **extra):
        self.producers[record].append(
            dict(name=name, kind=kind, result=result, premises=premises, **extra)
        )

    def _source(self, p):
        from .checks import ESCAPE, _ref_record

        for n, d in p.decls.items():
            if d.record or d.kind == "inductive":
                for c in d.constructors or ["mk"]:
                    self.constructors[n + "." + c] = n
            for target in d.value_deps:
                self.calls[target].add(n)
            if d.kind == "instance":
                self.instances.add(n)
            if d.record or not d.body.strip() or ESCAPE.search(d.body):
                continue
            pre = p.section_context(d) + " " + d.signature.removesuffix(d.type)
            inputs = {r for b in BINDER.finditer(pre) if (r := _ref_record(p, d, b[1]))}
            for r in inputs:
                self.consumers[r].add(n)

            def add(r, kind, result, line):
                if not r:
                    return
                circular = r in inputs or re.search(
                    rf"\b(?:Nonempty|Inhabited)\s+\(?{re.escape(r.split('.')[-1])}\b", pre
                )
                if circular:
                    kind = "forwarded"
                self._put(
                    r,
                    n,
                    kind,
                    single(result),
                    single(pre).rstrip(" :"),
                    inputs=sorted(inputs),
                    file=d.file,
                    line=line,
                    origin="source_guess",
                )

            m = RETURN.match(d.type)
            if m and not re.search(r"(?:→|->|↔)", d.type[: m.end() + 1]):
                r = _ref_record(p, d, m["t"])
                if r and not (re.search(r"→|->| = | ↔ ", d.type) and not m["sub"]):
                    kind = m["w"] or ("subtype" if m["sub"] else d.kind)
                    add(r, kind, d.type, d.line)
            for pattern, kind in ((LOCAL, "local"), (FIELD, "constructor")):
                for m in pattern.finditer(d.body):
                    r = _ref_record(p, d, m[1])
                    add(r, kind, m[0], d.body_line + d.body.count("\n", 0, m.start()))
            for m in re.finditer(r"\b(Classical\.choice|Nonempty\.intro|Exists\.intro)\b", d.body):
                self.sites[m[1]].append(
                    dict(caller=n, file=d.file, line=d.body_line + d.body.count("\n", 0, m.start()))
                )
                self.calls[m[1]].add(n)

    def _export(self, ir):
        """All declarations are indexed, including producers invisible from selected roots."""
        wrappers = {"Nonempty", "Exists", "Inhabited", "Subtype"}
        for n, d in ir.decls.items():
            if d.kind == "ctor":
                self.constructors[n] = d.induct
            i, premises = d.type, []
            while ir.tags[i] in (FORALL, MDATA, LET):
                if ir.tags[i] == FORALL:
                    domain = ir.head(ir.a[i])[0]
                    if domain:
                        self.consumers[domain].add(n)
                    premises.append(ir.a[i])
                i = ir.a[i] if ir.tags[i] == MDATA else ir.b[i]
            target, ids = ir.head(i)
            kind = d.kind
            if target in wrappers and ids:
                kind = target
                target, ids = ir.head(ids[0])
            if target and d.kind in ("thm", "def", "opaque") and d.value is not None:
                if n in self.consumers[target]:
                    kind = "forwarded"
                self._put(target, n, kind, i, premises, indices=ids, origin="export_observed")
        for n, d in ir.decls.items():
            if ir.native_stats:
                for target in ir.native_calls[n]:
                    self.calls[target].add(n)
                for i in ir.native_sites.get(n, ()):
                    target = ir.names[ir.a[ir.a[i]]]
                    self.sites[target].append(dict(caller=n, expr=i, first_arg=ir.b[i]))
                continue
            for i in ir.walk(d.value, *d.rules):
                if ir.tags[i] == CONST:
                    self.calls[ir.names[ir.a[i]]].add(n)
                elif ir.tags[i] == APP and ir.tags[ir.a[i]] == CONST:
                    t = ir.names[ir.a[ir.a[i]]]
                    if t in self.constructors or t in (
                        "Nonempty.intro",
                        "Classical.choice",
                        "Exists.intro",
                    ):
                        self.sites[t].append(dict(caller=n, expr=i, first_arg=ir.b[i]))
        self.frontier.update(ir.frontier)

    def source_constructors(self):
        """Only declarations containing constructor syntax. Retain even disconnected ones."""
        if not self.project:
            return
        for record, candidates in sorted(self.producers.items()):
            for item in candidates:
                if item["origin"] != "source_guess" or item["kind"] == "forwarded":
                    continue
                decl = self.project.decls[item["name"]]
                if not re.search(r"⟨|\.mk\b|\{\s*\w+\s*:=|^\s*\w+\s*:=", decl.body, re.M):
                    continue
                yield dict(
                    record=record,
                    name=decl.name,
                    file=decl.file,
                    line=decl.line,
                    result=item["result"],
                    premises=item["premises"],
                    origin="source_guess",
                )

    def result_projection(self, root):
        from .obligation_match import projection_path

        if self.project:
            return projection_path(self.project, root)
        return None

    def paths(self, record):
        """Join producers to local consumers and prior input producers, recording common callers."""
        result = []
        for row in self.producers.get(record, ()):
            n = row["name"]
            if row["kind"] == "forwarded":
                continue
            for caller in sorted(self.calls.get(n, ())):
                for arg in row.get("inputs", []):
                    for upstream in self.producers.get(arg, ()):
                        if upstream["kind"] == "forwarded":
                            continue
                        producer = upstream["name"]
                        common = self.calls.get(producer, set()) & self.calls.get(caller, set())
                        result.append(
                            dict(
                                producer=producer,
                                through=n,
                                consumer=caller,
                                index_substitution=row["result"],
                                common_callers=sorted(common),
                                evidence="source_guess",
                            )
                        )
        return result

    def describe(self, record):
        rows = []
        for row in self.producers.get(record, ()):
            n = row["name"]
            uses = sorted(self.calls.get(n, ()))
            status = (
                "unknown"
                if n in self.frontier or row["kind"] == "forwarded"
                else "conditional_constructor"
                if row["premises"]
                else "indexed_example"
            )
            rows.append(dict(row, uses=uses, scope=status))
        valid = [r for r in rows if r["scope"] != "unknown"]
        status = (
            "indexed_example"
            if any(r["scope"] == "indexed_example" for r in valid)
            else "conditional_constructor"
            if valid
            else "unlocated"
        )
        return dict(
            record=record,
            producers=rows,
            consumers=sorted(self.consumers.get(record, ())),
            paths=self.paths(record),
            producer_status=status,
            range_coverage="unknown",
            applied=any(r["uses"] for r in valid),
        )
