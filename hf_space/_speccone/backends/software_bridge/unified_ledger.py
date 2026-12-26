"""Portable, source-only lsa.ledger/2.0 backend and deterministic CI reports."""

from __future__ import annotations

import os
from collections import Counter, defaultdict
from pathlib import Path
from urllib.parse import quote

from ... import __version__
from ...canonical import canonical, digest
from ...ledger import SCHEMA, decide
from ...parser import SKIP_DIRS, eligible, excluded_path
from . import dafny_scanner, lean_scanner, verus_scanner
from ._baseline import compare
from ._source import MAX_BYTES, relative_name

SARIF_SCHEMA = (
    "https://docs.oasis-open.org/sarif/sarif/v2.1.0/errata01/os/schemas/sarif-schema-2.1.0.json"
)
BACKENDS = {".lean": lean_scanner, ".dfy": dafny_scanner, ".rs": verus_scanner}
_SKIP = SKIP_DIRS | {"target", "__pycache__"}
_EXTENSIONS = {"dafny": {".dfy"}, "verus": {".rs"}, "software": set(BACKENDS)}
TITLES = {
    "T0": "Trust boundary",
    "T1": "Potentially vacuous inputs",
    "T2": "Conclusion supplied as input",
    "T3": "Potential contract gap",
    "T4": "Detached ghost specification",
}


def scan_source(text: str | bytes, path):
    name = relative_name(path)
    backend = BACKENDS.get(Path(name).suffix)
    if not backend:
        raise ValueError("expected a .dfy, .rs or .lean source file")
    return backend.scan_source(text, name)


def _inputs(root, extensions, *, probe=False):
    if excluded_path(root) or not root.exists():
        raise ValueError("source root missing, excluded or symlinked")
    if root.is_file():
        if root.suffix in extensions:
            yield root, root.name
    elif root.is_dir():

        def fail(exc):
            raise exc

        for directory, dirs, files in os.walk(root, followlinks=False, onerror=fail):
            parent = Path(directory)
            dirs[:] = sorted(d for d in dirs if d not in _SKIP and eligible(d))
            if not probe and any((parent / d).is_symlink() for d in dirs):
                raise ValueError("symlinked source directory")
            for name in sorted(files):
                p = parent / name
                if p.suffix in extensions and eligible(name) and name != "lakefile.lean":
                    if p.is_symlink() or not p.is_file():
                        raise ValueError("symlinked or non-regular source")
                    yield p, p.relative_to(root).as_posix()
    else:
        raise ValueError("expected a source file or directory")


def _read(path, backend):
    # Defer Lean files until we know whether the full Lean engine should own the scan.
    auto = backend == "auto"
    groups = [{".dfy", ".rs"}, {".lean"}] if auto else [_EXTENSIONS[backend]]
    total = 0
    reports = []
    for i, extensions in enumerate(groups):
        if i and not reports:
            break
        for p, name in _inputs(Path(path), extensions, probe=auto and i == 0):
            with p.open("rb") as f:
                data = f.read(MAX_BYTES + 1)
            total += len(data)
            if total > 64 << 20:
                raise ValueError("project source limit exceeded")
            if auto and p.suffix == ".rs":
                doc = verus_scanner.scan_source(data, name, detect=True)
                if doc is None:
                    continue
            else:
                doc = scan_source(data, name)
            reports.append(doc)
    return reports


def scan_if_software(path):
    """Return None to select the full Lean engine for sources and Lean archives."""
    reports = _read(path, "auto")
    return build_ledger(reports) if reports else None


def scan(path, *, baseline=None, backend="software"):
    """Read regular files exactly once per tree, preserving raw-byte pins."""
    if backend not in _EXTENSIONS:
        raise ValueError("unknown software backend")
    return build_ledger(
        _read(path, backend),
        baseline=_read(baseline, backend) if baseline is not None else None,
    )


def _row(doc, decl, snapshot, signals):
    """Mirror the core scope contract. No independent reference or receipt is invented."""
    lang = doc["language"]
    anchor = decl["anchor"]
    name = decl["name"]
    clause = f"{lang}/{doc['file']}#{name}"
    signature = decl["signature"]
    binder = dict(root=name, signature=signature, trees={}, language=lang)
    cid = digest(
        dict(
            snapshot_id=snapshot,
            doc_hash=doc["sha256"],
            span_byte_start=anchor["span_byte_start"],
            span_byte_end=anchor["span_byte_end"],
            local_qualifier_hash=digest(signature),
            clause_path=clause,
        )
    )
    contract = dict(
        snapshot_id=snapshot,
        root_name=name,
        clause_path=clause,
        kind="scope",
        direction="coverage",
        reference=signature,
        expected_goal="",
        binder_scope=canonical(binder),
        shared_group="",
        material=False,
        polarity="positive",
        allowed_observations=[],
        representation="source",
        provenance="unreviewed",
    )
    contract_id = digest(contract)
    oid = digest(
        dict(
            claim_id=cid,
            contract_hash=contract_id,
            direction="coverage",
            shared_group="",
            binder_scope_hash=digest(contract["binder_scope"]),
        )
    )
    violations = sorted({f["evidence"]["token"] for f in signals if f["trust_block"]})
    axes = dict(
        trust="rejected" if violations else "not_checked",
        binding="unbound",
        review="pending",
        claim="unclear",
        proof="unknown",
        relation="unresolved",
        evidence="hint",
    )
    unresolved = ["No native verification or independent requirement binding."]
    unresolved.extend(x["message"] for x in doc["diagnostics"])
    assumptions = [
        dict(
            name=x["quote"],
            role="input",
            source=x,
            producer_status="unknown",
            binders=[],
            fields=[],
            producers=[],
            paths=[],
            uses=[],
            range_coverage="unknown",
        )
        for x in decl["clauses"]
        if x["kind"] == "requires"
    ]
    policy_rule, outcome = decide(axes)
    row = dict(
        family_id=None,
        snapshot_id=snapshot,
        claim_id=cid,
        obligation_id=oid,
        language=lang,
        doc_hash=doc["sha256"],
        document_role="source_only",
        quote=signature,
        root_name=name,
        qualifier_span=anchor,
        artifact_anchor=anchor,
        clause_path=clause,
        decl_id=name,
        type_digest=None,
        def_closure_digest=None,
        source_type_hash=digest(signature),
        contract_id=contract_id,
        contract=contract,
        reference_hash=digest(signature),
        reference_provenance="unreviewed",
        direction="coverage",
        preconditions=decl["requires"],
        postconditions=decl["ensures"],
        binder_tree=binder,
        shared_group="",
        allowed_observations=[],
        representation="source",
        bridge_ids=[],
        nontriviality_requirements=None,
        materiality=False,
        source_spans=[anchor] + decl["clauses"],
        export_meta=None,
        edges=[],
        assumptions=assumptions,
        constructors=[],
        unresolved=unresolved,
        axioms=None,
        signals=signals,
        witness_ids=[],
        receipts=None,
        inventory=None,
        script_checks=[],
        declared_scope="unclear",
        proof_scope="unknown",
        model_vote=None,
        independent_reviews=[],
        policy_inputs=axes,
        disclosure_quote=None,
        policy_rule=policy_rule,
        outcome=outcome,
        artifact_trust="TRUST_BLOCK" if violations else "NOT_CHECKED",
        trust_violations=violations,
        defect_id=None,
        primary_tag=None,
        secondary_tags=None,
        candidate_tags=[],
        declaration_kind=decl["kind"],
        ghost=decl["ghost"],
        has_body=decl["has_body"],
        attributes=decl["attributes"],
        clauses=decl["clauses"],
    )
    row["unknown_reasons"] = {
        k: "not established by source inspection" for k, v in row.items() if v is None
    }
    return row


def build_ledger(reports, *, baseline=None):
    reports = sorted(reports, key=lambda x: x["file"])
    manifest = {relative_name(r["file"]): r["sha256"] for r in reports}
    if not reports or len(reports) != len(manifest):
        raise ValueError("empty project or duplicate source")
    reference = {}
    gaps = []
    if baseline is not None:
        previous = sorted(baseline, key=lambda x: x["file"])
        reference = {relative_name(r["file"]): r["sha256"] for r in previous}
        if not reference or len(reference) != len(previous):
            raise ValueError("empty or duplicate baseline")
        reports = [dict(r, findings=list(r["findings"])) for r in reports]
        gaps = compare(reports, previous)
    pins = dict(
        project_manifest_hash=digest(manifest),
        doc_manifest_hash=digest(reference),
        toolchain_hash=None,
        dependency_lock_hash=digest({}),
        export_hash_or_null=None,
    )
    snapshot = digest(pins)
    rows, diagnostics, files, findings = [], gaps, [], []
    for r in reports:
        grouped = defaultdict(list)
        for f in r["findings"]:
            grouped[f["declaration_byte"]].append(f)
        for d in r["declarations"]:
            signals = grouped.pop(d["anchor"]["span_byte_start"], [])
            rows.append(_row(r, d, snapshot, signals))
        # File-level attributes can precede every declaration (including the first macro).
        if None in grouped:
            items = grouped.pop(None)
            a = items[0]
            extra = dict(
                name="<file>",
                kind="file",
                anchor=a,
                signature=a["quote"],
                clauses=[],
                ghost=False,
                has_body=False,
                attributes=[],
                requires=[],
                ensures=[],
            )
            rows.append(_row(r, extra, snapshot, items))
        if grouped:
            raise ValueError("unbound source finding")
        diagnostics.extend(r["diagnostics"])
        findings.extend(r["findings"])
        files.append(
            dict(
                file=r["file"],
                language=r["language"],
                sha256=r["sha256"],
                declarations=len(r["declarations"]),
                findings=len(r["findings"]),
                diagnostics=len(r["diagnostics"]),
            )
        )
    if len({row["obligation_id"] for row in rows}) != len(rows):
        raise ValueError("ambiguous source obligation")
    summary = dict(
        files=len(files),
        declarations=sum(x["declarations"] for x in files),
        findings=len(findings),
        diagnostics=len(diagnostics),
        native_checks=0,
        by_language=dict(Counter(x["language"] for x in files)),
        by_rule=dict(Counter(f["rule"] for f in findings)),
        by_outcome=dict(Counter(x["outcome"] for x in rows)),
    )
    return dict(
        schema=SCHEMA,
        mode="source_only",
        snapshot_id=snapshot,
        pins=pins,
        baseline=reference,
        files=files,
        rows=rows,
        row_digest=digest(rows),
        release_enabled=False,
        diagnostics=diagnostics,
        findings=findings,
        summary=summary,
    )


def _signal_rows(ledger):
    """Map source hits to their declaration even after a JSON round trip."""
    return {
        (f["file"], f["declaration_byte"]): row for row in ledger["rows"] for f in row["signals"]
    }


def _physical(anchor):
    return dict(
        artifactLocation=dict(uri=quote(anchor["file"], safe="/.-_")),
        region=dict(
            startLine=anchor["line"],
            startColumn=anchor["column"],
            endLine=anchor["end_line"],
            endColumn=anchor["end_column"],
            byteOffset=anchor["span_byte_start"],
            byteLength=anchor["span_byte_end"] - anchor["span_byte_start"],
        ),
    )


def to_sarif(ledger):
    """Produce one SARIF run for all languages. No untrusted source text in messages."""
    findings = ledger["findings"]
    rules = [
        dict(id=key, shortDescription=dict(text=TITLES[key.split("-")[-1]]))
        for key in sorted({x["rule"] for x in findings})
    ]
    results = []
    occurrences = Counter()
    owners = _signal_rows(ledger)
    for f in findings:
        row = owners[f["file"], f["declaration_byte"]]
        key = digest([f["file"], f["declaration"], f["rule"], f["quote"], f["evidence"]])
        occurrences[key] += 1
        fingerprint = digest([key, occurrences[key]])
        details = f["evidence"]
        message = f["message"]
        if "changes" in details:
            changes = [
                dict(
                    change=c["change"],
                    kind=c["source"]["kind"],
                    sha256=c["source"]["sha256"],
                    line=c["source"]["line"],
                    tokenHash=c["source"]["token_hash"],
                )
                for c in details["changes"]
            ]
            details = dict(operation=details["operation"], changes=changes)
            message += (
                " " + ", ".join(sorted({c["change"] + " " + c["kind"] for c in changes})) + "."
            )
        if "missing" in details:
            message += " Review " + ", ".join(details["missing"]) + "."
        result = dict(
            ruleId=f["rule"],
            level=f["severity"],
            message=dict(text=message),
            locations=[dict(physicalLocation=_physical(f))],
            partialFingerprints={"speccone/software/v1": fingerprint},
            properties=dict(
                language=f["language"],
                declaration=f["declaration"],
                obligationId=row["obligation_id"],
                claimId=row["claim_id"],
                outcome=row["outcome"],
                sourceSha256=f["sha256"],
                origin=f["origin"],
                evidence=details,
            ),
        )
        if f["related"]:
            result["relatedLocations"] = [
                dict(id=i, physicalLocation=_physical(a)) for i, a in enumerate(f["related"], 1)
            ]
        results.append(result)
    notes = [
        dict(
            level="warning",
            message=dict(text=d["message"]),
            locations=[
                dict(
                    physicalLocation=dict(
                        artifactLocation=dict(uri=quote(d["file"])),
                        region=dict(startLine=d["line"]),
                    )
                )
            ],
        )
        for d in ledger["diagnostics"]
    ]
    run = dict(
        tool=dict(
            driver=dict(name="SpecCone Software Bridge", semanticVersion=__version__, rules=rules)
        ),
        columnKind="unicodeCodePoints",
        results=results,
        invocations=[dict(executionSuccessful=not notes, toolExecutionNotifications=notes)],
        properties=dict(
            mode=ledger["mode"],
            snapshotId=ledger["snapshot_id"],
            releaseEnabled=False,
            summary=ledger["summary"],
        ),
    )
    return {"$schema": SARIF_SCHEMA, "version": "2.1.0", "runs": [run]}


def to_html(ledger):
    from ._html import render

    return render(ledger)
