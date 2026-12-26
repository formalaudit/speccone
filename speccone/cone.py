"""Portable per-export dossiers for downstream review."""

from __future__ import annotations

import hashlib
import json
import re
from dataclasses import asdict
from pathlib import Path

from .parser import closure


def dossier(engine, report, root, full=False):
    p = engine.p
    spec, reachable = engine.cones[root]
    evidence = [
        f
        for f in report["findings"]
        if root in f["roots"] or (f["rule"] == "S0" and f["declaration"] in reachable)
    ]
    witnesses = {
        w for x in report["headlines"][root]["hypotheses"].values() for w in x["constructions"]
    }
    keep = set(spec) | witnesses | {f["declaration"] for f in evidence}
    keep.update(p.decls[root].value_deps)
    # Include the definitions used in each companion witness and proof signature.
    keep = closure(keep, lambda n: p.decls[n].type_deps if p.decls[n].theorem else p.decls[n].deps)
    if full:
        keep.update(reachable)
    items = []
    ir = engine.ir
    edges = p.instances.edges if p.instances else {}
    candidate_edges = {n: sorted(edges[n]) for n in sorted(reachable & edges.keys())}
    candidates = edges.get(root, set())
    for n in sorted(keep, key=lambda k: (p.decls[k].file, p.decls[k].line)):
        d = p.decls[n]
        entry = {
            "name": n,
            "kind": d.kind,
            "file": d.file,
            "line": d.line,
            "end_line": d.end_line,
            "type_refs": sorted(d.type_deps),
            "body_refs": sorted(d.value_deps),
            "context": list(d.context),
            "opens": list(d.opens),
            "source": d.source,
            "role": "statement" if n in spec else "construction" if n in witnesses else "proof",
        }
        if n in candidates:
            entry["instance_candidate"] = True
            if n not in engine.explicit_cones[root]:
                entry["role"] = "instance_candidate"
        if d.fields:
            entry["fields"] = [asdict(f) for f in d.fields]
            entry["parents"] = list(d.parents)
        if d.constructors:
            entry["constructors"] = d.constructors
        if ir and n in ir.decls:
            entry["kernel_type_refs"] = sorted(ir.refs(n, "type"))
            entry["kernel_value_refs"] = sorted(ir.refs(n, "value"))
            entry["kernel_projections"] = ir.projections(n)
        items.append(entry)
    return {
        "root": root,
        "snapshot_id": report.get("ledger", {}).get("snapshot_id"),
        "source_edges": {n: sorted(p.decls[n].deps) for n in sorted(reachable)},
        **({"instance_candidate_edges": candidate_edges} if candidate_edges else {}),
        "export_edges": list(ir.provenance_edges(root)) if ir and root in ir.decls else None,
        "flow": engine.flows.get(root),
        "mode": report["mode"],
        **({"auto_export": report["auto_export"]} if "auto_export" in report else {}),
        "full_bodies": full,
        "summary": report["headlines"][root],
        "findings": evidence,
        "semantic_closure": sorted(spec),
        "local_closure": sorted(reachable),
        "local_edges": {
            n: sorted(p.decls[n].deps | edges.get(n, set())) for n in sorted(reachable)
        },
        "proof_bodies_omitted": sorted(reachable - keep),
        "declarations": items,
        "imports": {f: p.modules[f].imports for f in sorted({x["file"] for x in items})},
        "diagnostics": report["diagnostics"],
        "ambiguous_refs": report["ambiguous_refs"],
    }


def markdown(data):
    out = [
        "# " + data["root"],
        "",
        (
            f"Mode: {data['mode']}. "
            f"{len(data['semantic_closure'])} statement dependencies (including the root). "
            f"{len(data['local_closure'])} reachable local declarations."
        ),
        "Compact view includes the definitions, root, direct proof helpers and evidence. "
        "The JSON lists reachable names and any proof bodies omitted."
        if not data["full_bodies"]
        else "All reachable local bodies are included.",
        "",
        "## Observations",
        "",
    ]
    for f in data["findings"]:
        out.append(f"- {f['rule']} ({f['severity']}) {f['file']}:{f['line']} — {f['message']}")
    for n, t in data["summary"]["skeletons"].items():
        out.extend(["", "### " + n, "", t["pattern"]])
    for d in data["declarations"]:
        fence = "~" * max(
            3, 1 + max((len(m[0]) for m in re.finditer("~+", d["source"])), default=0)
        )
        out.extend(
            [
                "",
                "## " + d["name"],
                "",
                f"{d['file']}:{d['line']}–{d['end_line']} ({d['role']})",
                "",
                fence + "lean",
                *("variable " + v for v in d["context"]),
                d["source"],
                fence,
            ]
        )
    return "\n".join(out) + "\n"


def write_cones(engine, report, out: Path, full=False):
    out.mkdir(parents=True, exist_ok=True)
    index = {}
    for root in report["headlines"]:
        slug = re.sub(r"[^\w.-]", "_", root)[-48:].strip(".")
        base = slug + "-" + hashlib.sha256(root.encode()).hexdigest()[:12]
        data = dossier(engine, report, root, full)
        for ext, content in [
            ("json", json.dumps(data, ensure_ascii=False, sort_keys=True)),
            ("md", markdown(data)),
        ]:
            path = out / (base + "." + ext)
            if path.is_symlink():
                raise ValueError("Refusing to overwrite a symlink")
            path.write_text(content, encoding="utf-8")
        index[root] = base
    if (out / "index.json").is_symlink():
        raise ValueError("Refusing to overwrite a symlink")
    (out / "index.json").write_text(
        json.dumps(index, ensure_ascii=False, indent=2), encoding="utf-8"
    )
