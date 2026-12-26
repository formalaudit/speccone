"""Claim-level assumption ledger and ordered fail-closed decision policy."""

from __future__ import annotations

import re
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Iterable

from .canonical import POLICY, canonical, digest, file_hash, identity, loads, sha
from .contracts import Contract, ReplayResult
from .obligation_match import kernel_result, statement
from .parser import excluded_path
from .proof_closure import source_closure

SCHEMA = "lsa.ledger/2.0"
ENUMS = POLICY["enums"]


def decide(axes):
    if (
        not isinstance(axes, dict)
        or axes.keys() != ENUMS.keys()
        or any(axes[k] not in allowed for k, allowed in ENUMS.items())
    ):
        return "invalid", "REVIEW"
    for rule in POLICY["rules"]:
        if all(axes[k] in values for k, values in rule["when"].items()):
            return rule["id"], rule["out"]
    raise RuntimeError("policy has no default")


def classify(axes):
    return decide(axes)[1]


def span(raw: bytes, path: str, start: int, end: int, quote: str):
    if (
        not path
        or Path(path).is_absolute()
        or ".." in Path(path).parts
        or "\\" in path
        or not 0 <= start < end <= len(raw)
        or raw[start:end] != quote.encode()
    ):
        raise ValueError("invalid or mismatched source span")
    return dict(
        file=path,
        sha256=sha(raw),
        span_byte_start=start,
        span_byte_end=end,
        line=1 + raw.count(b"\n", 0, start),
        quote=quote,
    )


def claim_key(snapshot_id, doc_hash, start, end, qualifier, clause_path):
    return identity(
        "claim_id",
        snapshot_id=snapshot_id,
        doc_hash=doc_hash,
        span_byte_start=start,
        span_byte_end=end,
        local_qualifier_hash=digest(qualifier),
        clause_path=clause_path,
    )


@dataclass(frozen=True)
class Review:
    """Input from the audit authority, never deserialized from project files."""

    obligation_id: str
    reviewer: str
    scope: str
    proof: str
    relation: str
    rationale: str
    inventory_hash: str = ""
    agreed: bool = True
    tags: tuple = ()
    defect_id: str = ""


def bind_contract(row, contract):
    """Bind an independently authored contract before generating any candidates."""
    if (
        contract.snapshot_id != row["snapshot_id"]
        or contract.root_name != row["root_name"]
        or contract.clause_path != row["clause_path"]
        or contract.reference != row["quote"]
        or contract.shared_group != row["shared_group"]
        or contract.binder_scope != canonical(row["binder_tree"])
    ):
        raise ValueError("reference, clause or binder context changed")
    pending = dict(
        row,
        contract_id=contract.id,
        obligation_id=contract.obligation(row["claim_id"]),
        contract=asdict(contract),
        direction=contract.direction,
        materiality=contract.material,
        reference_provenance=contract.provenance,
        allowed_observations=list(contract.allowed_observations),
        representation=contract.representation,
        receipts=None,
        independent_reviews=[],
        policy_inputs=dict(
            row["policy_inputs"], binding="unbound", review="pending", evidence="hint"
        ),
        outcome="TRUST_BLOCK" if row["trust_violations"] else "REVIEW",
    )
    return adjudicate(pending, contract)


def adjudicate(
    row,
    contract,
    *,
    reviews: Iterable[Review] = (),
    inventory=None,
    replay: ReplayResult | None = None,
    model_vote=None,
):
    """Apply a signed-off review to one pinned obligation. Keep scope and proof separate."""
    reviews = list(reviews)
    oid = row["obligation_id"]
    bound = (
        contract.obligation(row["claim_id"]) == oid
        and row["contract_id"] == contract.id
        and row["snapshot_id"] == contract.snapshot_id
        and row["root_name"] == contract.root_name
        and row["quote"] == contract.reference
        and row["clause_path"] == contract.clause_path
        and row["shared_group"] == contract.shared_group
        and row["binder_tree"]
        and canonical(row["binder_tree"]) == contract.binder_scope
    )
    current = [r for r in reviews if r.obligation_id == oid and r.reviewer and r.rationale]
    agreed = (
        bool(current)
        and all(r.agreed is True for r in current)
        and len({(r.scope, r.proof, r.relation, r.inventory_hash) for r in current}) == 1
    )
    review = current[0] if agreed else None
    trusted = (
        replay
        if (
            bound
            and replay
            and replay.contract_id == contract.id
            and replay.obligation_id == oid
            and replay.receipt
        )
        else None
    )
    trust = "not_checked" if not trusted else trusted.status
    if trusted and (
        row.get("proof_closure_digest")
        and trusted.receipt.get("proof_closure_digest") != row["proof_closure_digest"]
        or row.get("type_digest")
        and trusted.receipt.get("root_type_hash") != row["type_digest"]
        or row.get("def_closure_digest")
        and trusted.receipt.get("definition_closure_hash") != row["def_closure_digest"]
    ):
        trust = "not_checked"
        trusted = None
    if row.get("trust_violations") or row.get("artifact_trust") == "TRUST_BLOCK":
        trust = "rejected"
    if (row.get("unresolved") or contract.provenance == "unreviewed") and trust == "verified":
        trust = "not_checked"
    evidence = "hint"
    if trust == "verified" and trusted and trusted.reason == contract.polarity + "_receipt":
        evidence = trusted.reason
    checked_inventory = bool(
        review
        and inventory
        and inventory.get("complete") is True
        and inventory.get("snapshot_id") == contract.snapshot_id
        and inventory.get("obligation_id") == oid
        and inventory.get("items")
        and review.inventory_hash == digest(inventory)
    )
    if checked_inventory and contract.direction == "disclosure":
        evidence = "inventory_review"
    relation = review.relation if review else "unresolved"
    if relation == "formal_conflict" and (not contract.material or contract.kind == "scope"):
        relation = "unresolved"
    if relation == "report_conflict" and (not contract.material or not row["disclosure_quote"]):
        relation = "unresolved"
    proof = review.proof if review else row["proof_scope"]
    if proof == "closed" and (row.get("proof_scope") == "readback_only" or not row["root_name"]):
        proof = "unknown"
    if proof == "missing" and not checked_inventory:
        proof = "unknown"
    claim = review.scope if review else row["declared_scope"]
    if claim in ("partial", "reduction") and not row.get("disclosure_quote"):
        claim = "unclear"
    axes = dict(
        trust=trust,
        binding="pinned" if bound and review else "unbound",
        review="agreed" if agreed else "disputed" if current else "pending",
        claim=claim,
        proof=proof,
        relation=relation,
        evidence=evidence,
    )
    rule, outcome = decide(axes)
    tags = [t for t in POLICY["priority"] if any(t in r.tags for r in current)]
    if outcome == "P0_REPORT":
        tags = ["T8"]
    if not outcome.startswith("P0"):
        tags = []
    return dict(
        row,
        policy_inputs=axes,
        policy_rule=rule,
        outcome=outcome,
        artifact_trust={"verified": "KERNEL_CLEAN", "rejected": "TRUST_BLOCK"}.get(
            trust, "NOT_CHECKED"
        ),
        declared_scope=claim,
        proof_scope=proof,
        model_vote=model_vote,
        independent_reviews=[asdict(r) for r in reviews],
        inventory=inventory,
        receipts=[trusted.receipt] if trusted else None,
        primary_tag=tags[0]
        if tags
        else "NONE"
        if outcome.startswith(("HONEST", "UNCONDITIONAL"))
        else None,
        secondary_tags=tags[1:] if tags else None,
        defect_id=(review.defect_id or oid) if review and outcome.startswith("P0") else None,
    )


def release(rows, protected, *, approved_reductions=()):
    """A caller supplies the *complete* protected set independently of the scan."""
    ids = set(protected)
    rows = list(rows)
    if (
        not ids
        or {x["obligation_id"] for x in rows} != ids
        or len(rows) != len(ids)
        or len({r["snapshot_id"] for r in rows}) != 1
    ):
        return False
    groups = {}
    for r in rows:
        scope = (
            "HONEST_CONDITIONAL" if r["obligation_id"] in approved_reductions else "UNCONDITIONAL"
        )
        if (
            r["outcome"] != scope
            or classify(r["policy_inputs"]) != scope
            or r["artifact_trust"] != "KERNEL_CLEAN"
            or not r["receipts"]
            or not r["independent_reviews"]
            or r["unresolved"]
        ):
            return False
        receipt = r["receipts"][0]
        if (
            receipt.get("independent_replay_result") != "accepted"
            or receipt.get("snapshot_id") != r["snapshot_id"]
            or receipt.get("obligation_id") != r["obligation_id"]
            or receipt.get("contract_id") != r["contract_id"]
            or receipt.get("unresolved_constants") != []
        ):
            return False
        group = r.get("shared_group")
        if group:
            binding = (
                receipt.get("shared_witness_hash"),
                r["allowed_observations"],
                r["representation"],
            )
            if not binding[0] or groups.setdefault(group, binding) != binding:
                return False
    return True


def _optional(root, name):
    path = root / name
    if not path.is_file():
        return None
    if path.is_symlink() or not path.resolve().is_relative_to(root.resolve()):
        raise ValueError("unsafe manifest path")
    return file_hash(path)


def _mapping(path, repo, roots):
    """An explicit local mapping binds bytes, never trust or independent sign-off."""
    if path is None:
        return []
    path = Path(path)
    if excluded_path(path):
        raise ValueError("excluded mapping")
    items = loads(path.read_bytes())
    rows = []
    for m in items:
        if (
            not isinstance(m, dict)
            or not isinstance(m.get("roots"), list)
            or not all(isinstance(n, str) for n in m["roots"])
        ):
            raise ValueError("expected an array of mapped root names")
        if (
            not isinstance(m.get("quote"), str)
            or not isinstance(m.get("file"), str)
            or type(m.get("start", 0)) is not int
            or not isinstance(m.get("clause"), str)
        ):
            raise ValueError("invalid mapping anchor")
        if (
            not isinstance(m.get("allowed_observations", []), list)
            or not all(isinstance(v, str) for v in m.get("allowed_observations", []))
            or not all(
                isinstance(m.get(k, ""), str)
                for k in ("qualifier", "shared_group", "representation")
            )
        ):
            raise ValueError("invalid qualifier or witness scope")
        if set(m) - {
            "file",
            "quote",
            "start",
            "clause",
            "roots",
            "scope",
            "direction",
            "shared_group",
            "allowed_observations",
            "qualifier",
            "role",
            "sha256",
            "representation",
        }:
            raise ValueError("unknown mapping key")
        f = repo / m["file"]
        if (
            not f.resolve().is_relative_to(repo.resolve())
            or excluded_path(f)
            or f.suffix not in (".md", ".tex", ".txt")
            or re.search(r"prompt|verdict|audit_log", f.name, re.I)
        ):
            raise ValueError("invalid mapped document")
        raw = f.read_bytes()
        if m.get("sha256", sha(raw)) != sha(raw):
            raise ValueError("stale mapping")
        quote = m["quote"]
        if "start" not in m and raw.count(quote.encode()) != 1:
            raise ValueError("ambiguous or missing quote")
        start = m.get("start", raw.find(quote.encode()))
        anchor = span(raw, m["file"], start, start + len(quote.encode()), quote)
        if m.get("qualifier", "") not in quote:
            raise ValueError("qualifier outside original quote")
        if (
            not m["clause"]
            or m["scope"] not in ENUMS["claim"]
            or m.get("direction", "coverage") not in ("coverage", "disclosure")
            or not set(m["roots"]).issubset(roots)
        ):
            raise ValueError("unknown scope, direction or mapped root")
        rows.append(dict(m, **{k: v for k, v in anchor.items() if k not in m}))
    return rows


def _disclosure_target(assumptions, signals, violations):
    """Attribute at most one candidate. Leave ambiguous scope at clause level."""
    axioms = {
        f["declaration"]
        for f in signals
        if f["rule"] == "S0"
        and f["evidence"].get("token") == "axiom"
        and f["declaration"] in violations
    }
    used = {
        a["name"]
        for a in assumptions
        if a["uses"] or any(b["projections"] for b in a.get("instance_bindings", ()))
    }
    for basis, names in (
        ("proof_axiom", axioms),
        ("projection", used),
        (
            "local_instance",
            {
                a["name"]
                for a in assumptions
                if a.get("instance_bindings") and a["producer_status"] == "unlocated"
            },
        ),
        ("single_input", {a["name"] for a in assumptions}),
    ):
        if names:
            return dict(name=next(iter(names)), basis=basis) if len(names) == 1 else None
    return None


def build_ledger(engine, report, root, tex=None, export=None, mapping=None):
    p = engine.p
    mapped = _mapping(mapping, root, report["headlines"])
    documents = {m["file"]: m["sha256"] for m in mapped}
    if mapping:
        documents["#mapping"] = digest(mapped)
    if tex:
        documents[report["coverage"][0]["file"] if report["coverage"] else Path(tex).name] = (
            file_hash(tex)
        )
    export_hash = None
    if export:
        # Bind exactly the bytes already parsed, even if a concurrent exporter
        # replaces a cache entry. Supplied gzip files retain their storage hash.
        export_hash = engine.ir.stream_digest if "auto_export" in report else file_hash(export)
    pins = dict(
        project_manifest_hash=digest(p.hashes),
        doc_manifest_hash=digest(documents),
        toolchain_hash=_optional(root, "lean-toolchain"),
        dependency_lock_hash=digest(
            {
                n: _optional(root, n)
                for n in ("lake-manifest.json", "lakefile.toml", "lakefile.lean")
            }
        ),
        export_hash_or_null=export_hash,
    )
    snapshot = identity("snapshot_id", **pins)
    rows, covered = [], set()
    constructors = list(engine.reverse.source_constructors())
    by_owner = {}
    for constructor in constructors:
        by_owner.setdefault(constructor["name"], []).append(constructor)

    def emit(m, n):
        d = p.decls.get(n)
        info = report["headlines"].get(n, {})
        k = info.get("kernel", {})
        signals = [
            f
            for f in report["findings"]
            if n
            and (n in f["roots"] or f["rule"] == "S0" and f["declaration"] in engine.cones[n][1])
        ]
        violations = set(k.get("nonstandard_axioms", []))
        for f in signals:
            if (
                f["evidence"].get("token") in {"sorry", "sorryAx", "admit", "axiom"}
                and f["declaration"] in engine.explicit_cones[n]
            ):
                violations.add(f["declaration"])
        instances = info.get("local_instances", {})
        assumptions = []
        for name, rec in info.get("hypotheses", {}).items():
            uses = [f for f in signals if f["rule"] == "S2" and f["evidence"].get("record") == name]
            assumptions.append(
                dict(
                    name=name,
                    role="instance" if name in instances else "input",
                    **({"instance_bindings": instances[name]} if name in instances else {}),
                    binders=rec["binders"],
                    fields=rec["proof_fields"],
                    producer_status=rec["producer_status"],
                    producers=rec["producers"],
                    paths=rec["paths"],
                    uses=uses,
                    range_coverage=rec["range_coverage"],
                    remaining="check application range",
                )
            )
        # Atomic proposition antecedents belong to the component that requires them.
        for component in info.get("components", []):
            for premise in component["inputs"]:
                if premise in info["hypotheses"]:
                    continue
                assumptions.append(
                    dict(
                        name=premise,
                        role="proposition",
                        binders=[],
                        component=component["position"],
                        fields=[],
                        producer_status="unknown",
                        producers=[],
                        paths=[],
                        uses=[],
                        range_coverage="unknown",
                        remaining="check proposition discharge",
                    )
                )
        signature = statement(p, d) if d else None
        if signature:
            for arg in signature["inputs"] or ():
                if not arg["record"] and (arg["proposition"] or arg["kind"] == "["):
                    name = " ".join(arg["domain"])
                    if arg["kind"] == "[" and any(
                        b["domain"] == name for bindings in instances.values() for b in bindings
                    ):
                        continue
                    if not any(a["name"] == name for a in assumptions):
                        assumptions.append(
                            dict(
                                name=name,
                                role="instance" if arg["kind"] == "[" else "proposition",
                                binders=[arg["name"]],
                                fields=[],
                                producer_status="unknown",
                                producers=[],
                                paths=[],
                                uses=[],
                                range_coverage="unknown",
                                remaining="check input discharge",
                            )
                        )
        disclosure = (
            m["quote"]
            if m["scope"] in ("partial", "reduction") or m.get("direction") == "disclosure"
            else None
        )
        clause = m["clause"]
        binder = {
            "trees": info.get("skeletons", {}),
            "root": n,
            "signature": d.signature if d else None,
        }
        cid = claim_key(
            snapshot,
            m["sha256"],
            m["span_byte_start"],
            m["span_byte_end"],
            m.get("qualifier", m["quote"]),
            clause,
        )
        contract = Contract(
            snapshot,
            n,
            clause,
            "scope",
            m.get("direction", "coverage"),
            m["quote"],
            "",
            canonical(binder),
            m.get("shared_group", ""),
            allowed_observations=tuple(m.get("allowed_observations", ())),
            representation=m.get("representation", ""),
        )
        row = {key: None for keys in POLICY["groups"].values() for key in keys}
        unknown = list(k.get("unresolved_constants", [])) + list(k.get("frontier", {}))
        if k.get("status") != "present":
            unknown.append("missing or incomplete export")
        if not n:
            unknown.append("unresolved mapping")
        if k and k.get("kind") != "thm":
            unknown.append("export root is not a theorem")
        if k.get("unsafe_or_partial"):
            unknown.append("unsafe or partial dependencies")
        if k.get("flow"):
            # The policy needs the union of blockers. Keep the two walks
            # independently inspectable, including edges from discarded terms.
            trace = engine.flows[n]
            row["return_path"] = {
                key: trace[key]
                for key in (
                    "resolution",
                    "return_unknown",
                    "return_edges",
                    "return_origins",
                    "return_binder_ids",
                    "external_boundaries",
                    "constructor",
                )
            }
            row["reachability"] = {
                key: trace[key] for key in ("status", "unknown", "edges", "input_calls")
            }
            unknown.extend(dict.fromkeys(trace["unknown"] + trace["return_unknown"]))
        row.update(
            snapshot_id=snapshot,
            doc_hash=m["sha256"],
            claim_id=cid,
            obligation_id=contract.obligation(cid),
            root_name=n,
            decl_id=n,
            components=info.get("components", []),
            assumption_tree=assumptions,
            assumptions=assumptions,
            producer_status={a["name"]: a["producer_status"] for a in assumptions},
            disclosure_quote=disclosure,
            document_role=m.get("role", "paper"),
            quote=m["quote"],
            clause_path=clause,
            qualifier_span={x: m[x] for x in ("file", "span_byte_start", "span_byte_end", "line")},
            source_spans=[
                {x: m[x] for x in ("file", "span_byte_start", "span_byte_end", "line", "sha256")}
            ],
            contract_id=contract.id,
            contract=dict(
                asdict(contract), allowed_observations=list(contract.allowed_observations)
            ),
            reference_hash=digest(contract.reference),
            reference_provenance=contract.provenance,
            direction=contract.direction,
            binder_tree=binder,
            shared_group=contract.shared_group,
            allowed_observations=list(contract.allowed_observations),
            representation=contract.representation,
            signals=signals,
            axioms=k.get("axioms"),
            trust_violations=sorted(violations),
            unresolved=unknown,
            proof_scope="readback_only"
            if info.get("readback", {}).get("proposition_equality")
            else "unknown",
            declared_scope=m["scope"],
            export_meta=report.get("export"),
            constructors=[x for a in assumptions for x in a["producers"]],
        )
        candidate = _disclosure_target(assumptions, signals, violations) if disclosure else None
        if candidate:
            row["disclosure_candidate"] = candidate
        for assumption in assumptions:
            assumption["disclosure_quote"] = (
                disclosure if candidate and candidate["name"] == assumption["name"] else None
            )
            assumption["index_substitutions"] = [
                path["index_substitution"] for path in assumption["paths"]
            ]
            assumption["use_sites"] = [
                dict(file=u["file"], line=u["line"], declaration=u["declaration"])
                for u in assumption["uses"]
            ]
            if assumption["uses"] and (
                assumption["role"] != "instance" or assumption["producer_status"] == "unlocated"
            ):
                assumption["role"] = "unresolved_bridge"
        if d:
            lines = p.lines[d.file]
            anchor = dict(
                file=d.file,
                line=d.line,
                sha256=p.hashes[d.file],
                span_byte_start=lines[d.line - 1],
                span_byte_end=lines[min(d.end_line, len(lines) - 1)],
            )
            row.update(
                artifact_anchor=anchor,
                source_statement=signature,
                source_proof_closure_digest=source_closure(p, n, engine.cones[n][1]),
                source_root_proof_hash=digest(d.body),
                source_type_hash=digest(
                    [context, d.signature] if (context := p.section_context(d)) else d.signature
                ),
                source_closure_hash=digest({x: p.decls[x].statement for x in engine.cones[n][0]}),
                proof_source_hash=digest({x: p.decls[x].body for x in engine.cones[n][1]}),
                edges=[dict(source=n, target=x, kind="source_guess") for x in sorted(d.deps)],
            )
            row["source_spans"].append(anchor)
            if instances:
                row["local_instances"] = instances
                row["edges"].extend(
                    dict(source=n, target=x, kind="source_guess", relation="instance_candidate")
                    for x in sorted(p.instances.edges.get(n, ()))
                )
            row["reachable_producers"] = []
            for x in sorted(engine.cones[n][1]):
                for producer in by_owner.get(x, ()):
                    callers = sorted(set(engine.reverse.calls.get(x, ())) & engine.cones[n][1])
                    if callers or x == n:
                        row["reachable_producers"].append(dict(producer, callers=callers))

            row["result_projection"] = (
                engine.reverse.result_projection(n)
                if row["reachable_producers"] or assumptions
                else None
            )
            row["proof_closure_digest"] = row["source_proof_closure_digest"]
            row["kernel_status"] = k.get("status", "unavailable")
            if k.get("status") in ("present", "incomplete"):
                if k["status"] == "present":
                    row["kernel_result_projection"] = kernel_result(
                        engine.ir, n, signature, row["result_projection"]
                    )
                fingerprints = engine.ir.fingerprints(n)
                row.update(fingerprints)
                row["export_proof_closure_digest"] = fingerprints["proof_closure_digest"]
                row["proof_closure_digest"] = digest(
                    [row["source_proof_closure_digest"], row["export_proof_closure_digest"]]
                )
                row["edges"].extend(
                    dict(source=n, target=x, kind=kind)
                    for kind in ("type", "value")
                    for x in k[kind + "_refs"]
                )
            row["proof_cache_key"] = digest(["proof/1", n, row["proof_closure_digest"], pins])
        if m.get("qualifier"):
            offset = m["quote"].index(m["qualifier"])
            begin = m["span_byte_start"] + len(m["quote"][:offset].encode())
            row["qualifier_span"].update(
                span_byte_start=begin,
                span_byte_end=begin + len(m["qualifier"].encode()),
                line=m["line"] + m["quote"][:offset].count("\n"),
            )
        row["candidate_tags"] = sorted(
            {t for f in signals for t in POLICY["tags"].get(f["rule"], [])},
            key=POLICY["priority"].index,
        )
        row = adjudicate(row, contract)
        row["unknown_reasons"] = {
            key: "not established by static inspection" for key, v in row.items() if v is None
        }
        rows.append(row)
        covered.add(n)

    for m in mapped:
        for name in m["roots"] or [None]:
            emit(m, name)
    for c in report["coverage"]:
        if any(
            m["file"] == c["file"]
            and c["span_byte_start"] <= m["span_byte_start"] < c["span_byte_end"]
            for m in mapped
        ):
            continue
        for name in [n for n in c["candidates"] if n in report["headlines"]] or [None]:
            emit(
                dict(
                    c, sha256=c["doc_hash"], line=c["start_line"], clause=c["id"], scope="unclear"
                ),
                name,
            )
    for n in sorted(report["headlines"].keys() - covered):
        d = p.decls[n]
        lines = p.lines[d.file]
        start = lines[d.line - 1]
        end = lines[min(d.end_line, len(lines) - 1)]
        emit(
            dict(
                file=d.file,
                sha256=p.hashes[d.file],
                line=d.line,
                span_byte_start=start,
                span_byte_end=end,
                quote=p.raw[d.file][start:end].decode(),
                clause=n,
                scope="unclear",
                role="source_only",
            ),
            n,
        )
    if len({r["obligation_id"] for r in rows}) != len(rows):
        raise ValueError("duplicate obligation")
    return dict(
        schema=SCHEMA,
        snapshot_id=snapshot,
        pins=pins,
        rows=rows,
        source_constructors=constructors,
        release_enabled=False,
        row_digest=digest(rows),
    )
