"""Reader for lean4export NDJSON format 3.1.0, including gzip streams.

Expression IDs index compact columns. Walks are iterative even on deeply nested apps.
The reader inspects supplied expressions. It does not type-check them or authenticate
the correspondence between an export and a source checkout.
"""

from __future__ import annotations

import gzip
import json
import os
from array import array
from collections.abc import Iterator
from dataclasses import dataclass
from pathlib import Path

from .canonical import digest, reject, unique
from .parser import closure, excluded_path

TAGS = (
    "bvar",
    "sort",
    "const",
    "app",
    "lam",
    "forallE",
    "letE",
    "proj",
    "natVal",
    "strVal",
    "mdata",
)
BVAR, SORT, CONST, APP, LAM, FORALL, LET, PROJ, NAT, STR, MDATA = range(len(TAGS))
TAG_ID = {tag: i for i, tag in enumerate(TAGS)}
TRUSTED = {"propext", "Classical.choice", "Quot.sound"}
ELIMINATORS = {"False.elim", "False.rec", "False.recOn", "absurd"}


@dataclass(slots=True)
class Constant:
    name: str
    kind: str
    type: int
    value: int | None
    rules: tuple[int, ...] = ()
    constructors: tuple[str, ...] = ()
    unsafe: bool = False
    params: int = 0
    fields: int | None = None
    induct: str | None = None
    universes: tuple[str, ...] = ()
    branches: tuple = ()
    minors: int = 0
    motives: int = 0
    indices: int = 0


class ExportIR:
    def __init__(self):
        self.meta = {}
        self.names = [""]
        self.name_parts = [None]
        self.loose = array("I")
        self._proj_ids = []
        self.frontier = {}
        self._named = {}
        self._hashes = {}
        self._member_hashes = {}
        self.native_stats = {}
        self._level_hashes = [digest(["zero"])]
        self.levels = [("zero", 0)]
        self.tags = bytearray()
        self.a, self.b = array("Q"), array("Q")
        self.extra = {}
        self.decls: dict[str, Constant] = {}
        self._refs = {}
        self._projections = {}

    def expr(self, i: int) -> dict:
        """Return one node, with its original child IDs and resolved names."""
        k, a, b = self.tags[i], self.a[i], self.b[i]
        out = {"ie": i, "kind": TAGS[k]}
        if k == CONST:
            out.update(name=self.names[a], us=self.extra.get(i, []))
        elif k == APP:
            out.update(fn=a, arg=b)
        elif k in (LAM, FORALL, LET):
            out.update(type=a, body=b, **self.extra[i])
        elif k == PROJ:
            out.update(typeName=self.names[b], struct=a, idx=self.extra[i])
        elif k == MDATA:
            out.update(expr=a, data=self.extra[i])
        else:
            out["value"] = self.extra[i] if k in (NAT, STR) else a
        return out

    def walk(self, *roots) -> Iterator[int]:
        """Visit each reachable expression exactly once, including let types and values."""
        seen = set()
        todo = [r for r in roots if r is not None]
        while todo:
            i = todo.pop()
            if i in seen:
                continue
            seen.add(i)
            yield i
            tag = self.tags[i]
            if APP <= tag <= LET:
                todo.append(self.b[i])
                todo.append(self.a[i])
                if tag == LET:
                    todo.append(self.extra[i]["value"])
            elif tag in (PROJ, MDATA):
                todo.append(self.a[i])

    def _inspect(self, name: str, part: str):
        key = (name, part)
        if key in self._refs:
            return self._refs[key]
        decl = self.decls[name]
        roots = (decl.type,) if part == "type" else (decl.value, *decl.rules)
        refs, projections = set(), []
        for i in self.walk(*roots):
            if self.tags[i] == CONST:
                refs.add(self.names[self.a[i]])
            elif self.tags[i] == PROJ:
                refs.add(self.names[self.b[i]])
                projections.append(i)
        if part == "value":
            refs.update(decl.constructors)
        self._projections[key] = projections
        self._refs[key] = refs
        return refs

    def refs(self, name, part="all"):
        if name not in self.decls:
            return set()
        if part == "all":
            return self._inspect(name, "type") | self._inspect(name, "value")
        if part not in ("type", "value"):
            raise ValueError("Expected type, value or all")
        return set(self._inspect(name, part))

    def projections(self, name: str, part="value"):
        self._inspect(name, part)
        return [self.expr(i) for i in self._projections[name, part]]

    def dependencies(self, name: str, mode="all"):
        if mode not in ("type", "all", "semantic"):
            raise ValueError("Unknown dependency mode")

        def edges(n):
            if mode == "semantic":
                return self.refs(
                    n,
                    "type"
                    if n in self.decls and self.decls[n].kind in ("thm", "opaque")
                    else "all",
                )
            return self.refs(n, mode)

        if name not in self.decls:
            raise KeyError(name)
        return closure([name], edges)

    def term_digest(self, expr):
        """Merkle digest independent of export-local Name, Level and Expr numbers."""
        if expr is None:
            return None
        while len(self._level_hashes) < len(self.levels):
            tag, value = self.levels[len(self._level_hashes)]
            if tag == "param":
                args = self.names[value]
            elif tag == "succ":
                args = self._level_hashes[value]
            else:
                args = [self._level_hashes[u] for u in value]
            self._level_hashes.append(digest([tag, args]))
        todo = [(expr, False)]
        table = self._hashes
        while todo:
            i, finish = todo.pop()
            if i in table:
                continue
            k, a, b = self.tags[i], self.a[i], self.b[i]
            if not finish:
                todo.append((i, True))
                if APP <= k <= LET:
                    todo.extend([(a, False), (b, False)])
                    if k == LET:
                        todo.append((self.extra[i]["value"], False))
                elif k in (PROJ, MDATA):
                    todo.append((a, False))
                continue
            node = self.expr(i)
            del node["ie"]
            if k == CONST:
                node["us"] = [self._level_hashes[u] for u in node["us"]]
            elif k == SORT:
                node["value"] = self._level_hashes[a]
            elif k == APP:
                node.update(fn=table[a], arg=table[b])
            elif k in (LAM, FORALL, LET):
                node.update(type=table[a], body=table[b])
                if k == LET:
                    node["value"] = table[node["value"]]
            elif k == PROJ:
                node["struct"] = table[a]
            elif k == MDATA:
                node["expr"] = table[a]
            table[i] = digest(node)
        return table[expr]

    def fingerprints(self, root):
        from .proof_closure import export_closure

        graph, gaps = export_closure(self, root)
        proof = dict(proof_closure_digest=graph, proof_frontier=gaps)
        closure = {}
        for n in self.spec_closure(root):
            d = self.decls.get(n)
            if not d or n in self.frontier:
                return proof
            closure[n] = (
                d.kind,
                d.universes,
                self.term_digest(d.type),
                d.constructors,
                None if d.kind in ("thm", "opaque") else self.term_digest(d.value),
                [self.term_digest(i) for i in d.rules],
                d.branches,
                d.unsafe,
            )
        d = self.decls[root]
        return dict(
            **proof,
            type_digest=self.term_digest(d.type),
            def_closure_digest=digest(closure),
            proof_digest=self.term_digest(d.value),
        )

    def spec_closure(self, root):
        return self.dependencies(root, "semantic")

    def proof_closure(self, root):
        return self.dependencies(root, "all")

    def provenance_edges(self, root, *, proof=True):
        """Yield typed declaration edges. A projection also records its actual receiver."""
        for n in sorted(self.proof_closure(root) if proof else self.spec_closure(root)):
            if n not in self.decls:
                yield dict(source=n, kind="unknown", target=None)
                continue
            d = self.decls[n]
            for t in sorted(self.refs(n, "type")):
                yield dict(source=n, kind="type", target=t)
            if not proof and d.kind in ("thm", "opaque"):
                continue
            for t in d.constructors:
                yield dict(source=n, kind="ctor", target=t)
            for t in sorted(self.refs(n, "value") - set(d.constructors)):
                kind = "rec_rhs" if d.rules else "value"
                yield dict(source=n, kind=kind, target=t)
            for proj in self.projections(n):
                yield dict(source=n, kind="projection", target=proj["typeName"], expr=proj)

    def bindings(self, name, part="value"):
        """Lexical occurrences, with binder paths. Same expr, different stacks are distinct."""
        root = getattr(self.decls[name], part)
        todo = [(root, (), None)] if root is not None else []
        seen = set()
        while todo:
            i, stack, parent = todo.pop()
            key = i, stack, parent
            if key in seen:
                continue
            seen.add(key)
            k, a, b = self.tags[i], self.a[i], self.b[i]
            if k == BVAR:
                if a >= len(stack):
                    raise ValueError(f"unbound bvar {a} at {i}")
                binder = stack[-1 - a]
                yield dict(
                    expr=i,
                    parent=parent,
                    index=a,
                    binder=binder,
                    name=self.extra[binder]["name"],
                    scope=list(stack),
                )
            elif k in (FORALL, LAM, LET):
                todo.extend([(a, stack, i), (b, stack + (i,), i)])
                if k == LET:
                    todo.append((self.extra[i]["value"], stack, i))
            elif k == APP:
                todo.extend([(a, stack, i), (b, stack, i)])
            elif k in (PROJ, MDATA):
                todo.append((a, stack, i))

    def trace(self, root, *, cache=None, **options):
        from .flow import Tracer

        if cache is None:
            return Tracer(self, root, **options).run()
        from copy import deepcopy

        from .proof_closure import export_closure

        graph, gaps = export_closure(self, root)
        if options.get("symbols") is not None:
            options["symbols"] = sorted(options["symbols"])
        # Events retain export-local IDs. Cross-file hits require an identical
        # stream as well as a matching proof, environment and tracing policy.
        stream = getattr(self, "stream_digest", None)
        key = digest(["trace/4", root, graph, self.meta, stream, options])
        if stream and not gaps and key in cache:
            return deepcopy(cache[key])
        out = Tracer(self, root, **options).run()
        out["proof_closure_digest"] = graph
        if (
            stream
            and not gaps
            and out["status"] != "unknown"
            and out["resolution"].startswith("resolved_")
        ):
            cache[key] = deepcopy(out)
        return out

    def head(self, i):
        """Strip application spines and metadata, retaining the ordered argument IDs."""
        args = []
        while self.tags[i] in (APP, MDATA):
            if self.tags[i] == APP:
                args.append(self.b[i])
            i = self.a[i]
        return (self.names[self.a[i]] if self.tags[i] == CONST else None), list(reversed(args))

    def record_hypotheses(self, name, records):
        """Find syntactic Π-domain heads under aliases, lets and conjunctions.

        There is no substitution or reduction of dependent applications here. Only
        constants actually present in the exported DAG can become candidates.
        """
        todo = [self.decls[name].type]
        seen, result = set(), set()
        while todo:
            i = todo.pop()
            if i in seen:
                continue
            seen.add(i)
            k = self.tags[i]
            if k == FORALL:
                domain, _ = self.head(self.a[i])
                if domain in records:
                    result.add(domain)
                todo.append(self.b[i])
            elif k in (LET, LAM):
                todo.append(self.b[i])
            elif k == MDATA:
                todo.append(self.a[i])
            else:
                const, args = self.head(i)
                if const == "And":
                    todo.extend(args)
                elif (
                    const in self.decls
                    and self.decls[const].kind == "def"
                    and self.decls[const].value is not None
                ):
                    todo.append(self.decls[const].value)
        return result

    def operator_sites(self, name, part="type"):
        """Resolved operator heads and actual arguments, without a guard judgment."""
        operations = {
            "Nat.sub",
            "Nat.div",
            "Int.ediv",
            "HDiv.hDiv",
            "Div.div",
            "Real.log",
            "sInf",
            "sSup",
            "sSup.sSup",
            "sInf.sInf",
            "SupSet.sSup",
            "InfSet.sInf",
        }
        d = self.decls[name]
        start = d.type if part == "type" else d.value
        nodes = list(self.walk(start))
        spine = {self.a[i] for i in nodes if self.tags[i] == APP}
        for i in nodes:
            if i in spine or self.tags[i] != APP:
                continue
            op, args = self.head(i)
            if op in operations:
                yield dict(
                    operator=op,
                    actuals=args,
                    expr=i,
                    part=part,
                    origin="export_observed",
                    guard="unresolved",
                )

    def audit(self, name: str):
        if name not in self.decls:
            return {"status": "absent"}
        deps = self.dependencies(name)
        missing = deps.difference(self.decls)
        axioms = sorted(n for n in deps if n in self.decls and self.decls[n].kind == "axiom")
        return {
            "status": "incomplete" if missing or deps.intersection(self.frontier) else "present",
            "frontier": {n: self.frontier[n] for n in sorted(deps.intersection(self.frontier))},
            "spec_closure": sorted(self.spec_closure(name)),
            "proof_closure": sorted(deps),
            "kind": self.decls[name].kind,
            "type_id": self.decls[name].type,
            "value_id": self.decls[name].value,
            "operator_sites": list(self.operator_sites(name)),
            "type_refs": sorted(self.refs(name, "type")),
            "type_closure": sorted(self.dependencies(name, "type")),
            "value_refs": sorted(self.refs(name, "value")),
            "type_projections": self.projections(name, "type"),
            "projections": self.projections(name),
            "direct_eliminators": sorted(self.refs(name, "value") & ELIMINATORS),
            "transitive_eliminators": sorted(deps & ELIMINATORS),
            "axioms": axioms,
            "nonstandard_axioms": sorted(set(axioms) - TRUSTED),
            "unsafe_or_partial": sorted(
                n for n in deps if n in self.decls and self.decls[n].unsafe
            ),
            "unresolved_constants": sorted(missing),
            "closure_size": len(deps),
        }

    def _expression(self, i, key, x):
        if type(i) is not int or i != len(self.tags):
            raise ValueError(f"Expected expression ID {len(self.tags)}, found {i}")
        k = TAG_ID[key]
        a = b = 0
        if k == APP:
            a, b = x["fn"], x["arg"]
        elif k == CONST:
            a = x["name"]
            if type(a) is not int or a <= 0 or a >= len(self.names):
                raise ValueError("Invalid constant name ID")
            if not isinstance(x["us"], list) or any(
                type(u) is not int or not 0 <= u < len(self.levels) for u in x["us"]
            ):
                raise ValueError("invalid universe argument")
            if x["us"]:
                self.extra[i] = x["us"]
        elif k in (LAM, FORALL, LET):
            a, b = x.pop("type"), x.pop("body")
            x["name"] = self._name(x["name"])
            if k != LET and x.get("binderInfo") not in (
                "default",
                "implicit",
                "strictImplicit",
                "instImplicit",
            ):
                raise ValueError("invalid binderInfo")
            if k == LET and (type(x["value"]) is not int or not 0 <= x["value"] < i):
                raise ValueError("Invalid let value")
            self.extra[i] = x
        elif k == PROJ:
            a, b = x["struct"], x["typeName"]
            self._name(b)
            if type(x["idx"]) is not int or x["idx"] < 0:
                raise ValueError("invalid projection index")
            self._proj_ids.append(i)
            self.extra[i] = x["idx"]
        elif k == MDATA:
            a, self.extra[i] = x["expr"], x["data"]
        elif k in (NAT, STR):
            if not isinstance(x, str) or k == NAT and not (x.isascii() and x.isdecimal()):
                raise ValueError("invalid literal")
            self.extra[i] = x
        else:
            a = x
        if type(a) is not int or type(b) is not int or min(a, b) < 0:
            raise ValueError("expected unsigned reference")
        if k == SORT and a >= len(self.levels):
            raise ValueError("unknown sort level")
        if (APP <= k <= LET and max(a, b) >= i) or (k in (MDATA, PROJ) and a >= i):
            raise ValueError(f"Forward expression reference in {i}")
        # Minimum surrounding binder depth. Validate at each declaration root.
        need = 0
        if k == BVAR:
            need = a + 1
        elif k == APP:
            need = max(self.loose[a], self.loose[b])
        elif k in (LAM, FORALL, LET):
            need = max(self.loose[a], self.loose[b] - 1)
            if k == LET:
                need = max(need, self.loose[self.extra[i]["value"]])
        elif k in (MDATA, PROJ):
            need = self.loose[a]
        self.loose.append(need)
        self.tags.append(k)
        self.a.append(a)
        self.b.append(b)

    def _name(self, i):
        if type(i) is not int or i < 0:
            raise ValueError("Negative name ID")
        return self.names[i]

    def _decl(self, kind, x):
        n = self._name(x["name"])
        if not n or n in self.decls:
            raise ValueError(f"Duplicate or empty declaration {n}")
        value = x.get("value") if kind in ("def", "opaque", "thm") else None
        if kind in ("def", "opaque", "thm") and value is None:
            self.frontier[n] = "missing value"
        rules = tuple(rule["rhs"] for rule in x.get("rules", ()))
        ctors = tuple(self._name(idx) for idx in x.get("ctors", ()))
        for i in (x["type"], value, *rules):
            if i is not None and (type(i) is not int or not 0 <= i < len(self.tags)):
                raise ValueError(f"Unknown expression ID {i}")
            if i is not None and self.loose[i]:
                raise ValueError(f"unbound bvar in {n}, expression {i}")
        if x["type"] is None:
            raise ValueError("missing declaration type")
        self.decls[n] = Constant(
            n,
            kind,
            x["type"],
            value,
            rules,
            ctors,
            x.get("isUnsafe", False) or x.get("safety", "safe") != "safe",
            x.get("numParams", 0),
            x.get("numFields"),
            self._name(x["induct"]) if "induct" in x else None,
            tuple(map(self._name, x.get("levelParams", ()))),
            tuple((self._name(r["ctor"]), r.get("nfields", 0)) for r in x.get("rules", ())),
            x.get("numMinors", 0),
            x.get("numMotives", 0),
            x.get("numIndices", 0),
        )

    def finish(self):
        for n, d in self.decls.items():
            if d.kind == "ctor" and (
                d.induct not in self.decls or n not in self.decls[d.induct].constructors
            ):
                self.frontier[n] = "orphan constructor"
            if d.kind == "inductive":
                for c in d.constructors:
                    if c not in self.decls or self.decls[c].induct != n:
                        self.frontier[n] = "missing or mismatched constructor"
            if any(c not in self.decls for c, _ in d.branches):
                self.frontier[n] = "unresolved recursor branch"
            if d.kind in ("def", "thm") and d.value is not None:
                i = d.value
                while self.tags[i] in (LAM, MDATA):
                    i = self.b[i] if self.tags[i] == LAM else self.a[i]
                if self.tags[i] == PROJ and self.tags[self.a[i]] == BVAR and self.a[self.a[i]] == 0:
                    ty = self.names[self.b[i]]
                    if n.rpartition(".")[0] == ty:
                        self._named[ty, self.extra[i]] = n
        for i in self._proj_ids:
            n = self.names[self.b[i]]
            d = self.decls.get(n)
            if d and len(d.constructors) == 1:
                c = self.decls.get(d.constructors[0])
                if c and c.fields is not None and self.extra[i] >= c.fields:
                    raise ValueError(f"projection index out of bounds at {i}")
            elif d:
                raise ValueError(f"non-structure projection at {i}")

    def add(self, row):
        if len(row) != (2 if row.keys() & {"ie", "in", "il"} else 1):
            raise ValueError("unexpected or ambiguous record")
        if "ie" in row:
            i = row.pop("ie")
            if len(row) != 1:
                raise ValueError("Malformed expression")
            self._expression(i, *row.popitem())
        elif "in" in row:
            if type(row["in"]) is not int or row.pop("in") != len(self.names):
                raise ValueError("Unexpected name ID")
            key, x = row.popitem()
            pre = self._name(x["pre"])
            if key not in ("str", "num"):
                raise ValueError("Invalid name component")
            suffix = x["str"] if key == "str" else str(x["i"])
            self.name_parts.append((x["pre"], key, x.get("i", suffix)))
            if key == "num" and (type(x["i"]) is not int or x["i"] < 0):
                raise ValueError("bad numeric name")
            if "." in suffix or (
                key == "str"
                and (suffix.isdecimal() or "«" in suffix or "»" in suffix or not suffix)
            ):
                suffix = suffix.replace("«", "««").replace("»", "»»")
                suffix = "«" + suffix + "»"
            self.names.append(pre + "." + suffix if pre else suffix)
        elif "il" in row:
            if type(row["il"]) is not int or row.pop("il") != len(self.levels):
                raise ValueError("Unexpected universe ID")
            k, arg = row.popitem()
            if k not in ("param", "succ", "max", "imax"):
                raise ValueError(f"Unknown universe kind {k}")
            if k == "param":
                self._name(arg)
            else:
                children = [arg] if k == "succ" else arg
                if len(children) != (1 if k == "succ" else 2) or any(
                    type(u) is not int or not 0 <= u < len(self.levels) for u in children
                ):
                    raise ValueError("invalid level")
            self.levels.append((k, arg))
        elif "inductive" in row:
            for group, kind in (("types", "inductive"), ("ctors", "ctor"), ("recs", "rec")):
                for x in row["inductive"][group]:
                    self._decl(kind, x)
        else:
            kind, x = row.popitem()
            if kind not in ("def", "thm", "axiom", "quot", "opaque"):
                raise ValueError(f"Unsupported record {kind}")
            self._decl(kind, x)


def load_export(path: str | Path | None, *, backend=None) -> ExportIR | None:
    if path is None:
        return None
    path = Path(path)
    if excluded_path(path):
        raise ValueError("Excluded export path")
    if path.suffix == ".gz":
        with path.open("rb") as f:
            if f.read(2) != b"\x1f\x8b":
                raise ValueError("invalid gzip header")
    from .native import available, load

    backend = backend or os.environ.get("SPECCONE_IR_BACKEND", "auto")
    if backend not in ("auto", "native", "python"):
        raise ValueError("unknown IR backend")
    if backend == "native" or (backend == "auto" and available()):
        if not available():
            raise ValueError("run speccone build-native first")
        try:
            ir = load(path)
        except (KeyError, IndexError, AttributeError, TypeError, OverflowError) as exc:
            raise ValueError(f"invalid export metadata: {exc}") from exc
        ir.stream_digest = ir.native_stats["raw_sha256"]
        return ir
    import hashlib

    ir = ExportIR()
    stream_hash = hashlib.sha256()
    decode = json.JSONDecoder(object_pairs_hook=unique, parse_constant=reject).decode
    with (gzip.open if path.suffix == ".gz" else open)(path, "rb") as stream:
        for line, raw in enumerate(stream, 1):
            try:
                stream_hash.update(raw)
                row = decode(raw.decode("utf-8"))
                if not isinstance(row, dict) or not row:
                    raise ValueError("Expected a record")
                if line == 1:
                    if set(row) != {"meta"}:
                        raise ValueError("malformed metadata")
                    ir.meta = row["meta"]
                    if ir.meta["format"]["version"] != "3.1.0":
                        raise ValueError("Expected lean4export format 3.1.0")
                else:
                    ir.add(row)
            except (
                KeyError,
                TypeError,
                AttributeError,
                OverflowError,
                IndexError,
                ValueError,
            ) as exc:
                raise ValueError(f"Invalid export at line {line}: {exc}") from exc
    if not ir.meta or not ir.decls:
        raise ValueError("Empty export or no declarations")
    ir.finish()
    ir.stream_digest = stream_hash.hexdigest()
    return ir
