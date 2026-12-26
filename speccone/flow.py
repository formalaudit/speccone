"""Bounded provenance over lean4export terms, not a kernel or a type checker.

There are two observations of the same IR and transfer functions. Return demand
delays arguments and stops at the first blocker on each demanded path. The
eager observation retains argument and projection evidence for the auditor,
including operands discarded by a helper. It cannot certify a return origin.
Both observations together spend at most the caller's evaluation budget.
"""

from __future__ import annotations

from dataclasses import dataclass, field

from .export_ir import APP, BVAR, CONST, FORALL, LAM, LET, MDATA, NAT, PROJ, STR

# Permission to READ a body, never a trusted answer. In particular choose and
# choose_spec lead to Classical.choice, not to the witness of Exists.intro.
# Order lemmas may reach other mathematical lemmas or a typeclass function.
TRANSPORT = {"Eq.rec", "Eq.recOn", "Eq.ndrec", "Eq.mp", "Eq.mpr", "cast", "Eq.subst", "Eq.substr"}
BODY = TRANSPORT | set(
    """
    id rfl inferInstance trivial absurd of_eq_true of_eq_false Ne Ne.symm eq_self
    Function.comp Function.const Function.curry Function.uncurry
    flip Set.ofPred instOfNatNat Not Not.intro And.elim And.left And.right Prod.fst Prod.snd
    Subtype.val Subtype.property Exists.elim Or.elim False.elim
    Eq.symm Eq.trans congr congrArg congrArg₂ congrFun congrFun' congr_arg congr_arg₂
    congr_fun dite ite Decidable.byCases Decidable.isTrue Decidable.isFalse
    Decidable.decide Decidable.reflects_decide Decidable.byContradiction Classical.byContradiction
    Classical.choose Classical.choose_spec
    Classical.indefiniteDescription Classical.indefiniteDescription._proof_1 Classical.propDecidable
    le_trans LE.le.trans Nat.le_trans lt_of_lt_of_le
    abs_le Nat.cast Int.cast Nat.rawCast Int.rawCast GE.ge
    instHMul instHSub instHAdd instHDiv instHPow instHSMul Zero.toOfNat0 One.toOfNat1
    """.split()
)
# Stable wire format shared with native/ir_walk.cpp::lower. The first three
# words are lambda count, stripped body ID, and operation. Arguments in CALL
# are (expression ID, input slot or NA), in application order.
INPUT, FIELD, COMPOSE, CALL = range(4)
NA = 0xFFFFFFFF


def lower(ir, root):
    """Compile a lambda's result as a transfer over its *actual* binder slots."""

    def strip(i):
        while ir.tags[i] == MDATA:
            i = ir.a[i]
        return i

    def slot(i):
        i = strip(i)
        return arity - ir.a[i] - 1 if ir.tags[i] == BVAR and ir.a[i] < arity else NA

    b, arity = strip(root), 0
    while ir.tags[b] == LAM:
        arity += 1
        b = strip(ir.b[b])
    if not arity:
        return None
    if slot(b) != NA:
        return arity, b, INPUT, slot(b)
    if ir.tags[b] == PROJ and slot(ir.a[b]) != NA:
        return arity, b, FIELD, slot(ir.a[b]), ir.b[b], ir.extra[b]
    if ir.tags[b] != APP:
        return None
    inner = strip(ir.b[b])
    if ir.tags[inner] == APP:
        triple = slot(ir.a[b]), slot(ir.a[inner]), slot(ir.b[inner])
        if NA not in triple:
            return arity, b, COMPOSE, *triple, inner
    h, ids = b, []
    while ir.tags[h] == APP:
        ids.append(ir.b[h])
        if len(ids) > 64:
            return None
        h = strip(ir.a[h])
    return arity, b, CALL, h, *(v for i in reversed(ids) for v in (i, slot(i)))


def local_helper(name, symbols):
    """Recognize private and generated children of a source declaration.

    Sharing the project's top namespace, by itself, is insufficient. Even a
    recognized child must have a safe body and is evaluated under the same
    checks as the caller. Recursive calls cannot be a resolution certificate.
    """
    if name.startswith("_private."):
        _, sep, name = name.partition(".0.")
        if not sep:
            return False
        if name in symbols:
            return True
    while True:
        parent, sep, suffix = name.rpartition(".")
        if suffix.startswith("instDecidableEq"):
            base = suffix.removeprefix("instDecidableEq")
            return bool(base) and (parent + "." + base if parent else base) in symbols
        if not sep:
            return False
        if suffix == "congr_simp" and parent.rpartition(".")[0] in symbols:
            return True
        if not (
            suffix.startswith(("_proof_", "_simp_", "_sparseCasesOn_", "_aux_", "eq_"))
            or suffix in {"_f", "ext", "congr_simp", "else_eq", "ctorIdx", "_unary"}
        ):
            return False
        if parent in symbols:
            return True
        name = parent


@dataclass(frozen=True, slots=True)
class Value:
    origins: frozenset = frozenset()  # (binder ID, display name, field path)
    parts: tuple = ()
    closure: tuple = ()  # declaration, expression, captured environment
    ctor: str = ""
    deferred: tuple = ()
    alternatives: tuple = ()
    imprecise: bool = False
    literal_id: int | None = None  # distinguish different literals in branch joins
    _hash: int = field(init=False, repr=False, compare=False)

    def __post_init__(self):
        # Captured environments form shared DAGs. Visit each child once.
        object.__setattr__(
            self,
            "_hash",
            hash(
                (
                    self.origins,
                    self.parts,
                    self.closure,
                    self.ctor,
                    self.deferred,
                    self.alternatives,
                    self.imprecise,
                    self.literal_id,
                )
            ),
        )

    def __hash__(self):
        return self._hash


EMPTY = Value()


def union(values):
    """Lossy join, for diagnostic edges only. Never an origin certificate."""
    origins = frozenset().union(*(v.origins for v in values))
    return Value(origins, imprecise=True) if origins else EMPTY


def labels(v):
    return sorted({".".join((name, *path)) for _, name, path in v.origins})


class Limit(Exception):
    pass


class Tracer:
    def __init__(self, ir, root, *, symbols=None, budget=60000, path_limit=16):
        self.ir, self.root = ir, root
        self.symbols = None if symbols is None else set(symbols)
        self.budget, self.path_limit = budget, path_limit
        self.named = {n: (ty, j) for (ty, j), n in ir._named.items()}
        self.plans = getattr(ir, "native_transfers", None)
        self.python_plans = {}
        self.access = {}
        self.demand = False

    def plan(self, i):
        if self.plans is not None:
            return self.plans.get(i)
        if i not in self.python_plans:
            self.python_plans[i] = lower(self.ir, i)
        return self.python_plans[i]

    def allowed(self, d):
        # For the actual return, follow *every* available safe definition.
        # call() has already rejected opaque/unsafe declarations and missing
        # bodies. The broad argument audit retains its project boundary to
        # avoid forcing entire library implementations in discarded operands.
        if self.demand and d.kind == "def":
            return True
        name = d.name
        if self.symbols is None or name in self.symbols or name in BODY:
            return True
        if name not in self.access:
            plan = self.plan(d.value)
            self.access[name] = (
                (plan is not None and plan[2] in (INPUT, FIELD, COMPOSE))
                or ".match_" in name
                or name.endswith((".casesOn", ".recOn"))
                or local_helper(name, self.symbols)
            )
        return self.access[name]

    def forwarder(self, d, args):
        """An extra in-export helper can merely repackage its arguments.

        Require saturation, and verify that every data slot of the returned
        constructor or projection is a bound variable. Executing the plan
        still performs the ordinary declaration and projection checks.
        """
        plan = self.plan(d.value)
        if not plan or plan[2] != CALL or len(args) < plan[0]:
            return False
        ir, head = self.ir, plan[3]
        if ir.tags[head] != CONST:
            return False
        callee = ir.decls.get(ir.names[ir.a[head]])
        if not callee or callee.unsafe or callee.name in ir.frontier:
            return False
        slots = plan[5::2]
        if callee.kind == "ctor" and callee.fields:
            return len(slots) == callee.params + callee.fields and all(
                j != NA for j in slots[callee.params :]
            )
        if callee.name in self.named:
            project = self.plan(callee.value)
            return bool(
                project
                and project[2] == FIELD
                and len(slots) == project[0]
                and slots[project[3]] != NA
            )
        return False

    def edge(self, owner, i, kind, target, value, **kwargs):
        if (
            value.origins
            or kind in ("constructs", "projection", "unknown", "transport")
            or self.demand
        ):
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

    def stop(self, owner, i, name, d):
        kind = (
            "external_definition_boundary" if d and d.kind == "def" else "external_theorem_boundary"
        )
        self.external[name] = kind
        self.unknown_at(owner, i, f"{kind} {name}")

    def argument(self, owner, i, env):
        if not self.demand:
            return self.eval(owner, i, env)
        if self.ir.tags[i] == BVAR and self.ir.a[i] < len(env):
            return env[-1 - self.ir.a[i]]
        return Value(deferred=(owner, i, env))

    def force(self, v):
        return self.eval(*v.deferred) if v.deferred else v

    def join(self, values):
        if not self.demand:
            return values[0] if len(values) == 1 else union(values)
        # Keep unlike constructors/functions separate until all applications
        # and projections have been performed. A mixed result is inconclusive.
        xs = tuple(dict.fromkeys(values))
        return xs[0] if len(xs) == 1 else Value(union(xs).origins, alternatives=xs)

    def select(self, v, ty, idx, owner, i, case=None):
        v = self.force(v)
        if v.alternatives:
            return self.join([self.select(x, ty, idx, owner, i, case) for x in v.alternatives])
        target = self.ir._named.get((ty, idx), f"{ty}.#{idx}")
        field = target.rsplit(".", 1)[-1]
        parent = self.ir.decls.get(ty)
        if not parent or ty in self.ir.frontier or parent.kind != "inductive" or parent.unsafe:
            self.unknown_at(owner, i, "invalid projection parent " + ty)
            return EMPTY
        if case and len(parent.constructors) > 1:
            # The first field of an inl is not the first field of an inr.
            target = f"{case}.#{idx}"
            field = f"{case.rpartition('.')[2]}.#{idx}"
        if v.imprecise:
            # A branch can consume an input function's result. Its actual
            # layout is unknown, so never synthesize a path on that result.
            self.unknown_at(owner, i, "unresolved receiver " + target)
            return v if case else EMPTY
        if v.ctor:
            c = self.ir.decls.get(v.ctor)
            if not c or c.induct != ty or idx >= len(v.parts):
                self.unknown_at(owner, i, "mismatched projection " + target)
                return EMPTY
            result = self.force(v.parts[idx])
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
        if v.deferred and args:
            # A suspended constructor/projection may still need its final
            # arguments. Apply them before testing its saturation.
            return self.eval(*v.deferred, actual=args)
        v = self.force(v)
        if not args:
            return v
        if v.alternatives:
            return self.join([self.apply(x, args, owner, i) for x in v.alternatives])
        if v.closure:
            callee, expr, stack = v.closure
            return self.eval(callee, expr, stack, args)
        if self.demand and v == EMPTY and self.unknown:
            return EMPTY
        self.unknown_at(owner, i, "unresolved higher-order application")
        self.edge(owner, i, "consumes", "bound function", v)
        # A bound function is itself an input use. Retain this observation
        # for callers without turning its result into a projected input.
        if not self.demand and v.origins:
            return union((v, *args))
        return EMPTY

    def recursor(self, owner, i, d, args):
        # Parameters, motives, minors, indices, major, then suffix arguments.
        start = d.params + d.motives
        end = start + d.minors
        pos = end + d.indices
        if len(args) <= pos:
            self.unknown_at(owner, i, "partial recursor " + d.name)
            return EMPTY
        major = self.force(args[pos])
        if not d.branches:
            # From False one may eliminate to any type. Demand the
            # contradiction, but never present it as the returned data.
            self.unknown_at(owner, i, "empty elimination " + d.name)
            return EMPTY
        if major.alternatives:
            return self.join(
                [
                    self.recursor(owner, i, d, args[:pos] + (v,) + args[pos + 1 :])
                    for v in major.alternatives
                ]
            )
        if owner == d.name and not major.ctor:
            # We are inside a rule RHS forcing an induction hypothesis on
            # symbolic data. The first split is valid, but repeated symbolic
            # descent has no decreasing concrete constructor to inspect.
            self.unknown_at(owner, i, "symbolic recursion " + d.name)
            return EMPTY
        if self.demand and not (major.ctor or major.origins):
            if not self.unknown:
                self.unknown_at(owner, i, "unresolved major " + d.name)
            return EMPTY
        # Equality elimination does not split on an arbitrary proof. In
        # particular we cannot erase a cast of a function and drop its suffix.
        if any(ctor == "Eq.refl" for ctor, _ in d.branches) and major.ctor != "Eq.refl":
            self.unknown_at(owner, i, "unresolved transport " + d.name)
            return EMPTY
        if self.demand and not major.ctor:
            # Never conclude agreement from a truncated set of alternatives.
            first = self.ir.decls[d.branches[0][0]]
            parent = self.ir.decls.get(first.induct)
            if (
                not parent
                or first.induct in self.ir.frontier
                or set(parent.constructors) != {c for c, _ in d.branches}
            ):
                self.unknown_at(owner, i, "incomplete alternatives " + d.name)
                return EMPTY
        results = []
        for branch, (ctor, nfields) in enumerate(d.branches):
            if major.ctor and major.ctor != ctor:
                continue
            c = self.ir.decls.get(ctor)
            if (
                start + branch >= end
                or not c
                or c.kind != "ctor"
                or c.fields != nfields
                or ctor in self.ir.frontier
                or c.unsafe
            ):
                self.unknown_at(owner, i, "unsupported recursor " + d.name)
                continue
            fields = (
                major.parts
                if major.ctor
                else tuple(self.select(major, c.induct, j, owner, i, ctor) for j in range(nfields))
            )
            self.edge(owner, i, "rec_rhs", ctor, major, branch=branch, rhs=d.rules[branch])
            # The exported rule accounts for induction hypotheses and reordering.
            results.append(
                self.eval(d.name, d.rules[branch], (), args[:end] + fields + args[pos + 1 :])
            )
        if not results:
            self.unknown_at(owner, i, "unresolved branch " + d.name)
            return EMPTY
        return self.join(results)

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
        if d is None or name in ir.frontier or d.unsafe or d.kind in ("axiom", "opaque"):
            self.stop(owner, i, name, d)
            return EMPTY
        if d.kind == "ctor":
            parent = ir.decls.get(d.induct)
            if (
                not parent
                or parent.kind != "inductive"
                or d.induct in ir.frontier
                or parent.unsafe
                or d.fields is None
                or len(args) != d.params + d.fields
            ):
                self.unknown_at(owner, i, "partial or overapplied constructor " + name)
                return EMPTY
            parts = args[d.params :]
            self.edge(owner, i, "constructs", name, combined, arguments=list(ids))
            return Value(union(parts).origins, parts, ctor=name)
        if name in TRANSPORT:
            self.edge(owner, i, "transport", name, combined)
        if d.kind == "rec":
            return self.recursor(owner, i, d, args)
        if d.kind in ("quot", "inductive"):
            if self.demand:
                self.unknown_at(owner, i, "unsupported primitive " + name)
                return EMPTY
            return combined
        if d.value is None:
            self.stop(owner, i, name, d)
            return EMPTY
        if name in self.named:
            # Use the exported receiver slot, not the number of type parameters
            # guessed from the parent. Unsaturated projections remain functions.
            plan = self.plan(d.value)
            if plan and plan[2] == FIELD and len(args) >= plan[0]:
                value = self.select(args[plan[3]], ir.names[plan[4]], plan[5], owner, i)
                return self.apply(value, args[plan[0] :], owner, i)
        if name.endswith((".casesOn", ".recOn")):
            self.edge(owner, i, "consumes", name, combined)
        if not self.allowed(d) and not self.forwarder(d, args):
            # The eager census keeps the historical trigger for an import.
            # A demanded closed fact must also stop, even with no input labels.
            hit = self.demand or combined.origins or any(v.closure for v in args)
            if not hit:
                typ = d.type
                for _ in args:
                    while ir.tags[typ] == MDATA:
                        typ = ir.a[typ]
                    if ir.tags[typ] != FORALL:
                        break
                    typ = ir.b[typ]
                while ir.tags[typ] == MDATA:
                    typ = ir.a[typ]
                hit = ir.tags[typ] == FORALL
            if hit:
                self.stop(owner, i, name, d)
            # No provenance is propagated out of an uninterpreted call.
            # Its argument edges remain available in the eager audit.
            return EMPTY
        if not args and ir.tags[d.value] == LAM:
            return Value(closure=(name, d.value, ()))
        # Preserve the legacy may-use edge of a reflexive cast, including
        # over-application. Certification always evaluates the actual body.
        if not self.demand and name in ("Eq.mp", "Eq.mpr", "cast") and len(args) >= 4:
            if args[2].ctor == "Eq.refl" and ir.decls["Eq.refl"].induct == "Eq":
                return self.apply(args[3], args[4:], owner, i)
            if len(args) > 4 or args[3].closure or args[3].parts:
                self.unknown_at(owner, i, "unresolved transport " + name)
                return EMPTY
        out = self.eval(name, d.value, (), args, tuple(ir.extra.get(head, ())))
        self.edge(owner, i, "result_component", name, out)
        return out

    def eval(self, owner, i, env=(), actual=(), levels=()):
        # The reader computes exactly how many enclosing de Bruijn slots
        # can occur in this expression. Unrelated captures must not defeat
        # memoization (especially for large, closed arithmetic subproofs).
        need = self.ir.loose[i]
        if need < len(env):
            env = env[-need:] if need else ()
        key = owner, i, env, actual, levels
        if key in self.cache:
            return self.cache[key]
        if key in self.active:
            self.unknown_at(owner, i, "recursive flow")
            return EMPTY
        self.budget -= 1
        if self.budget < 0:
            raise Limit
        self.active.add(key)
        result = self.step(owner, i, env, actual)
        self.active.remove(key)
        self.cache[key] = result
        return result

    def step(self, owner, i, env, args):
        ir = self.ir
        plan = None
        if not env and args and ir.tags[i] in (LAM, MDATA):
            d = ir.decls[owner]
            if d.value == i or i in d.rules:
                plan = self.plan(i)
        while ir.tags[i] in (LAM, LET, MDATA):
            k = ir.tags[i]
            if k == MDATA:
                i = ir.a[i]
                continue
            if k == LET:
                val = self.argument(owner, ir.extra[i]["value"], env)
            elif args:
                val, args = args[0], args[1:]
                if val.origins:
                    self.edge(owner, i, "substitution", ir.extra[i]["name"], val)
            else:
                return Value(closure=(owner, i, env))
            env += (val,)
            i = ir.b[i]
        if plan and plan[1] == i and len(env) == plan[0]:
            op, slot = plan[2:4]
            if op == INPUT:
                return self.apply(env[slot], args, owner, i)
            if op == FIELD:
                v = self.select(env[slot], ir.names[plan[4]], plan[5], owner, i)
                return self.apply(v, args, owner, i)
            if op == COMPOSE:
                v = (
                    self.argument(owner, plan[6], env)
                    if self.demand
                    else self.apply(env[plan[4]], (env[plan[5]],), owner, plan[6])
                )
                return self.apply(env[slot], (v, *args), owner, i)
            if op == CALL:
                ids = tuple(plan[4::2])
                vals = (
                    tuple(
                        env[j] if j != NA else self.argument(owner, x, env)
                        for x, j in zip(ids, plan[5::2])
                    )
                    + args
                )
                if ir.tags[slot] == CONST:
                    return self.call(owner, i, slot, ids, vals)
                return self.eval(owner, slot, env, vals)
        k = ir.tags[i]
        if k == APP:
            head, ids = i, []
            while ir.tags[head] in (APP, MDATA):
                if ir.tags[head] == APP:
                    ids.append(ir.b[head])
                head = ir.a[head]
            ids.reverse()
            vals = tuple(self.argument(owner, x, env) for x in ids) + args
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
        if k == FORALL and not self.demand:
            return union(
                (self.eval(owner, ir.a[i], env), self.eval(owner, ir.b[i], env + (EMPTY,)))
            )
        if self.demand and k in (NAT, STR) and not args:
            return Value(ctor="literal", literal_id=i)
        return EMPTY

    def observe(self, demand):
        self.demand = demand
        self.edges, self.unknown, self.external = [], set(), {}
        self.cache, self.active = {}, set()
        ir, n = self.ir, self.root
        d = ir.decls[n]
        i, value, binds = d.value, EMPTY, []
        if i is None or n in ir.frontier or d.unsafe or d.kind in ("axiom", "opaque"):
            self.stop(n, d.type, n, d)
        else:
            while ir.tags[i] in (LAM, MDATA):
                if ir.tags[i] == MDATA:
                    i = ir.a[i]
                    continue
                self.binder(binds, i)
                i = ir.b[i]
            env = tuple(self.input(b) for b in binds)
            try:
                value = self.eval(n, i, env)
                seen_functions = set()
                while value.closure:
                    if value in seen_functions:
                        self.unknown_at(n, i, "recursive function result")
                        break
                    seen_functions.add(value)
                    owner, term, captured = value.closure
                    self.binder(binds, term)
                    value = self.eval(owner, term, captured, (self.input(binds[-1]),))
                # Audit every returned constructor field, including proof lambdas.
                todo, forced, pending = [(value, False)], set(), set()
                while todo:
                    v, exit_node = todo.pop()
                    if exit_node:
                        pending.remove(v)
                        forced.add(v)
                        continue
                    v = self.force(v)
                    if v in forced:
                        continue
                    if v in pending:
                        self.unknown_at(n, i, "recursive result field")
                        continue
                    pending.add(v)
                    todo.append((v, True))
                    todo.extend((x, False) for x in v.parts)
                    todo.extend((x, False) for x in v.alternatives)
                    if v.closure:
                        owner, term, captured = v.closure
                        actual = EMPTY
                        if demand:
                            key = f"{owner}/field@{term}"
                            actual = Value(frozenset([(key, ir.extra[term]["name"], ())]))
                        todo.append((self.eval(owner, term, captured, (actual,)), False))
                    elif demand and not (v.ctor or v.origins or v.alternatives or self.unknown):
                        self.unknown_at(n, i, "unsupported result")
            except Limit:
                self.unknown_at(n, i, "evaluation budget exceeded")
            except RecursionError:
                self.unknown_at(n, i, "interpreter recursion limit")
        return value, binds

    @staticmethod
    def input(b):
        return Value(frozenset([(b["id"], b["name"], ())]))

    def binder(self, binds, term):
        ir = self.ir
        binds.append(
            dict(
                id=f"{self.root}/{len(binds)}@{term}",
                name=ir.extra[term]["name"],
                expr=term,
                type=ir.a[term],
                record=ir.head(ir.a[term])[0],
                binderInfo=ir.extra[term]["binderInfo"],
            )
        )

    def run(self):
        initial = self.budget
        value, binders = self.observe(True)
        remaining = max(self.budget, 0)
        resolution = "unresolved"
        if self.external:
            resolution = "external_boundary"
        elif not self.unknown:
            if value.alternatives:
                self.unknown_at(self.root, self.ir.decls[self.root].value, "ambiguous branches")
            elif value.ctor:
                resolution = "resolved_from_constructor"
            elif len(value.origins) == 1:
                resolution = "resolved_from_input"
        stops, external, returned = self.unknown, self.external, self.edges
        observed, observed_binders = self.observe(False)
        # Keep demanded closed facts visible even to legacy audit consumers.
        self.unknown.update(x for x in stops if ": external_" in x)
        # status describes the original broad may-use audit. A complete
        # may-use audit can still have no unique return (e.g. if p then x else y).
        # The ledger and trace cache consult the return walk separately.
        return dict(
            root=self.root,
            binders=observed_binders,
            edges=self.edges,
            result=labels(observed),
            unknown=sorted(self.unknown),
            status="unknown" if self.unknown else "may_flow",
            resolution=resolution,
            external_boundaries=sorted(external),
            boundary_kinds=external,
            return_unknown=sorted(stops),
            return_steps=initial - remaining,
            observation_steps=remaining - max(self.budget, 0),
            return_edges=returned,
            return_binders=binders,
            input_calls=sorted(
                {
                    x
                    for e in self.edges
                    if e["kind"] == "consumes" and e["target"] == "bound function"
                    for x in e["origins"]
                }
            ),
            return_origins=labels(value) if resolution == "resolved_from_input" else [],
            return_binder_ids=sorted({k for k, _, _ in value.origins})
            if resolution == "resolved_from_input"
            else [],
            constructor=value.ctor if resolution == "resolved_from_constructor" else None,
        )
