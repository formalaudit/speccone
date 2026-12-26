"""Context-sensitive abstract evaluation of exported proof terms.

Each value carries origins and, for a constructor, distinct child values. Functions
can be partially applied. Recursive calls read the previous approximation until
the union stabilizes or a budget is hit. No reduction here is a kernel check.
"""

from __future__ import annotations

from dataclasses import dataclass, field

from .export_ir import APP, BVAR, CONST, FORALL, LAM, LET, MDATA, PROJ


@dataclass(frozen=True, slots=True)
class Value:
    origins: frozenset = frozenset()  # (binder ID, display name, field path)
    parts: tuple = ()
    closure: tuple = ()  # declaration, expression, captured environment
    ctor: str = ""
    _hash: int = field(init=False, repr=False, compare=False)

    def __post_init__(self):
        # Captured environments form shared DAGs. Visit each child once.
        object.__setattr__(self, "_hash", hash((self.origins, self.parts, self.closure, self.ctor)))

    def __hash__(self):
        return self._hash


EMPTY = Value()


def union(values):
    return Value(frozenset().union(*(v.origins for v in values)))


def labels(v):
    return sorted({".".join((name, *path)) for _, name, path in v.origins})


class Limit(Exception):
    pass


class Tracer:
    def __init__(self, ir, root, *, symbols=None, budget=60000, path_limit=16):
        self.ir, self.root = ir, root
        self.symbols = None if symbols is None else set(symbols)
        self.budget, self.path_limit = budget, path_limit
        self.edges, self.unknown = [], set()
        self.cache, self.previous, self.active = {}, {}, set()
        self.named = {n: (ty, j) for (ty, j), n in ir._named.items()}

    def edge(self, owner, i, kind, target, value, **kwargs):
        if value.origins or kind in ("constructs", "projection", "unknown"):
            self.edges.append(
                dict(
                    source=owner,
                    expr=i,
                    kind=kind,
                    target=target,
                    origins=labels(value),
                    binder_ids=sorted({key for key, _, _ in value.origins}),
                    **kwargs,
                )
            )

    def unknown_at(self, owner, i, why):
        self.unknown.add(f"{owner}@{i}: {why}")
        self.edge(owner, i, "unknown", why, EMPTY)

    def select(self, v, ty, idx, owner, i):
        target = self.ir._named.get((ty, idx), f"{ty}.#{idx}")
        field = target.rsplit(".", 1)[-1]
        if v.parts and idx < len(v.parts):
            result = v.parts[idx]
        else:
            paths = set()
            for key, name, path in v.origins:
                if len(path) >= self.path_limit:
                    self.unknown_at(owner, i, "field path budget")
                    paths.add((key, name, path))
                else:
                    paths.add((key, name, path + (field,)))
            result = Value(frozenset(paths))
        self.edge(owner, i, "projection", target, result, index=idx, receiver=labels(v))
        return result

    def apply(self, v, args, owner, i):
        if not args:
            return v
        if v.closure:
            callee, expr, stack = v.closure
            return self.eval(callee, expr, stack, args)
        self.unknown_at(owner, i, "unresolved higher-order application")
        self.edge(owner, i, "consumes", "bound function", v)
        return union((v, *args))

    def call(self, owner, i, head, ids, args):
        ir = self.ir
        name = ir.names[ir.a[head]]
        d = ir.decls.get(name)
        combined = union(args)
        for pos, arg in enumerate(args):
            if arg.origins:
                self.edge(
                    owner,
                    i,
                    "argument",
                    name,
                    arg,
                    position=pos,
                    actual=ids[pos] if pos < len(ids) else None,
                    universes=ir.extra.get(head, []),
                )
        if d is None or name in ir.frontier:
            self.unknown_at(owner, i, name)
            return combined
        if name in self.named:
            ty, idx = self.named[name]
            pos = ir.decls[ty].params
            if len(args) > pos:
                result = self.select(args[pos], ty, idx, owner, i)
                return self.apply(result, args[pos + 1 :], owner, i)
        if d.kind == "ctor":
            if d.fields is not None and len(args) < d.params + d.fields:
                self.unknown_at(owner, i, "partial constructor " + name)
                return combined
            parts = args[d.params :]
            self.edge(owner, i, "constructs", name, combined, arguments=list(ids))
            return Value(union(parts).origins, parts, ctor=name)
        if name in ("Eq.rec", "Eq.mp", "Eq.mpr", "Eq.ndrec", "cast", "Eq.recOn"):
            self.edge(owner, i, "transport", name, combined)
            # Only direct reflexivity justifies erasing an equality transport.
            # Argument positions include the implicit type and motive parameters.
            if name == "Eq.recOn":
                arity, proof, payload = 6, 4, 5
            elif name in ("Eq.rec", "Eq.ndrec"):
                arity, proof, payload = 6, 5, 3
            else:
                arity, proof, payload = 4, 2, 3
            if len(args) < arity:
                self.unknown_at(owner, i, "partial transport " + name)
                return combined
            if len(ids) > proof:
                h, params = ir.head(ids[proof])
                refl = ir.decls.get("Eq.refl")
                if (
                    h == "Eq.refl"
                    and len(params) == 2
                    and refl is not None
                    and refl.kind == "ctor"
                    and refl.induct == "Eq"
                    and h not in ir.frontier
                ):
                    return self.apply(args[payload], args[arity:], owner, i)
            if len(args) > arity or args[payload].parts or args[payload].closure:
                self.unknown_at(owner, i, "unresolved transport " + name)
            return combined
        if d.kind == "rec":
            # Recursor layout: parameters, motives, minors, indices, major.
            start = d.params + d.motives
            end = start + d.minors
            pos = end + d.indices
            if len(args) <= pos or not d.branches:
                self.unknown_at(owner, i, "partial or empty recursor " + name)
                return combined
            major = args[pos]
            results = []
            for branch, (ctor, nfields) in enumerate(d.branches):
                if major.ctor and major.ctor != ctor:
                    continue
                if start + branch >= end:
                    self.unknown_at(owner, i, "unsupported recursor " + name)
                    continue
                fields = major.parts or tuple(
                    self.select(major, ctor.rpartition(".")[0], j, owner, i) for j in range(nfields)
                )
                self.edge(owner, i, "rec_rhs", ctor, major, branch=branch, rhs=d.rules[branch])
                # The rule RHS handles induction hypotheses and reordering of fields.
                rhs = d.rules[branch]
                out = self.eval(name, rhs, (), args[:end] + fields + args[pos + 1 :])
                results.append(out)
            if not results:
                self.unknown_at(owner, i, "unresolved branch " + name)
                return combined
            return results[0] if len(results) == 1 else union(results)
        if name.endswith((".casesOn", ".recOn")):
            self.edge(owner, i, "consumes", name, combined)
        if d.kind == "axiom" or d.kind in ("quot", "inductive"):
            return combined
        if d.value is None or d.kind == "opaque":
            self.unknown_at(owner, i, "opaque " + name)
            return combined
        if (
            self.symbols is not None
            and name not in self.symbols
            and not (".match_" in name or name.endswith((".casesOn", ".recOn")))
        ):
            # A partially applied import can itself be the returned proof
            # function. Its remaining binders have no origins yet.
            typ = d.type
            for _ in args:
                while ir.tags[typ] == MDATA:
                    typ = ir.a[typ]
                if ir.tags[typ] != FORALL:
                    break
                typ = ir.b[typ]
            while ir.tags[typ] == MDATA:
                typ = ir.a[typ]
            if combined.origins or any(v.closure for v in args) or ir.tags[typ] == FORALL:
                self.unknown_at(owner, i, "boundary " + name)
            return combined
        if not args and ir.tags[d.value] == LAM:
            return Value(closure=(name, d.value, ()))
        out = self.eval(name, d.value, (), args, tuple(ir.extra.get(head, ())))
        self.edge(owner, i, "result_component", name, out)
        return out

    def eval(self, owner, i, env=(), actual=(), levels=()):
        key = owner, i, env, actual, levels
        if key in self.cache:
            return self.cache[key]
        if key in self.active:
            self.cycles.add(key)
            return self.previous.get(key, EMPTY)
        self.budget -= 1
        if self.budget < 0:
            raise Limit
        self.active.add(key)
        result = self.step(owner, i, env, actual)
        if key in self.cycles and key in self.previous:
            result = union((self.previous[key], result))
        self.active.remove(key)
        self.cache[key] = result
        return result

    def step(self, owner, i, env, args):
        ir = self.ir
        while ir.tags[i] in (LAM, LET, MDATA):
            k = ir.tags[i]
            if k == MDATA:
                i = ir.a[i]
                continue
            if k == LET:
                val = self.eval(owner, ir.extra[i]["value"], env)
            elif args:
                val, args = args[0], args[1:]
                self.edge(owner, i, "substitution", ir.extra[i]["name"], val)
            else:
                return Value(closure=(owner, i, env))
            env += (val,)
            i = ir.b[i]
        k = ir.tags[i]
        if k == APP:
            head, ids = i, []
            while ir.tags[head] in (APP, MDATA):
                if ir.tags[head] == APP:
                    ids.append(ir.b[head])
                head = ir.a[head]
            ids.reverse()
            vals = tuple(self.eval(owner, x, env) for x in ids) + args
            if ir.tags[head] == CONST:
                return self.call(owner, i, head, ids, vals)
            return self.eval(owner, head, env, vals)
        if k == CONST:
            return self.call(owner, i, i, (), args)
        if k == BVAR:
            if ir.a[i] >= len(env):
                self.unknown_at(owner, i, "unbound bvar")
                return EMPTY
            return self.apply(env[-1 - ir.a[i]], args, owner, i)
        if k == PROJ:
            obj = self.eval(owner, ir.a[i], env)
            return self.apply(
                self.select(obj, ir.names[ir.b[i]], ir.extra[i], owner, i), args, owner, i
            )
        if k == FORALL:
            return union(
                (self.eval(owner, ir.a[i], env), self.eval(owner, ir.b[i], env + (EMPTY,)))
            )
        return EMPTY

    def run(self):
        ir, n = self.ir, self.root
        d = ir.decls[n]
        i, value, binds = d.value, EMPTY, []
        if i is None:
            self.unknown_at(n, d.type, "missing body")
        else:
            while ir.tags[i] in (LAM, MDATA):
                if ir.tags[i] == MDATA:
                    i = ir.a[i]
                    continue
                name = ir.extra[i]["name"]
                key = f"{n}/{len(binds)}@{i}"
                binds.append(
                    dict(
                        id=key,
                        name=name,
                        expr=i,
                        type=ir.a[i],
                        record=ir.head(ir.a[i])[0],
                        binderInfo=ir.extra[i]["binderInfo"],
                    )
                )
                i = ir.b[i]
            env = tuple(Value(frozenset([(b["id"], b["name"], ())])) for b in binds)
            try:
                while True:
                    self.cycles = set()
                    self.cache.clear()
                    self.edges.clear()
                    value = self.eval(n, i, env)
                    # An eta-reduced proof can return an unapplied helper. Give the
                    # remaining parameters distinct root IDs rather than empty origins.
                    seen_functions = set()
                    del binds[len(env) :]
                    while value.closure:
                        if value in seen_functions:
                            self.unknown_at(n, i, "recursive function result")
                            break
                        seen_functions.add(value)
                        owner, term, captured = value.closure
                        label = ir.extra[term]["name"]
                        binder_id = f"{n}/{len(binds)}@{term}"
                        binds.append(
                            dict(
                                id=binder_id,
                                name=label,
                                expr=term,
                                type=ir.a[term],
                                record=ir.head(ir.a[term])[0],
                                binderInfo=ir.extra[term]["binderInfo"],
                            )
                        )
                        actual = Value(frozenset([(binder_id, label, ())]))
                        value = self.eval(owner, term, captured, (actual,))
                    # Force a function result and any constructor fields containing a proof lambda.
                    todo, forced = [value], set()
                    while todo:
                        v = todo.pop()
                        if v in forced:
                            continue
                        forced.add(v)
                        todo.extend(v.parts)
                        if v.closure:
                            owner, term, captured = v.closure
                            todo.append(self.eval(owner, term, captured, (EMPTY,)))
                    changed = {k: self.cache[k] for k in self.cycles}
                    if changed == self.previous:
                        break
                    self.previous = changed
            except (Limit, RecursionError):
                self.unknown_at(n, i, "evaluation budget exceeded")
        return dict(
            root=n,
            binders=binds,
            edges=self.edges,
            result=labels(value),
            unknown=sorted(self.unknown),
            status="unknown" if self.unknown else "may_flow",
        )
