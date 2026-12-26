"""Format adapters for a ledger. Registry outputs are local appendices."""

from __future__ import annotations

from .canonical import canonical
from .ledger import SCHEMA


def alignment(ledger):
    if ledger["schema"] != SCHEMA:
        raise ValueError("unsupported ledger")
    return dict(
        tool="SpecCone",
        schema=SCHEMA,
        snapshot_id=ledger["snapshot_id"],
        claims=[
            {
                k: r[k]
                for k in (
                    "claim_id",
                    "obligation_id",
                    "clause_path",
                    "root_name",
                    "qualifier_span",
                    "doc_hash",
                    "quote",
                    "disclosure_quote",
                    "declared_scope",
                    "proof_scope",
                    "producer_status",
                    "outcome",
                    "artifact_trust",
                    "shared_group",
                )
            }
            for r in ledger["rows"]
        ],
    )


def formalization_yaml(ledger):
    # A flow-style JSON object is a YAML 1.2 value. Only the optional freeform
    # alignment section is ours to write. Do not invent authors or review status.
    return "alignment: " + canonical({"speccone": alignment(ledger)}) + "\n"


def palomar(ledger):
    return dict(
        kind="scope_appendix",
        alignment=alignment(ledger),
        main_results=[
            dict(
                declaration=r["root_name"],
                file=r["artifact_anchor"]["file"],
                axioms=r["axioms"],
                scope=r["declared_scope"],
                obligation_id=r["obligation_id"],
            )
            for r in ledger["rows"]
            if r["root_name"] and r["artifact_anchor"]
        ],
        limitations="Static inventory only. Supply a pinned commit and Comparator evidence separately.",
    )


def md(value):
    return (
        str(value).replace("|", "\\|").replace("\n", " ").replace("<", "&lt;").replace(">", "&gt;")
    )


def markdown(ledger):
    lines = [
        "## Assumption ledger",
        "",
        "Snapshot `" + ledger["snapshot_id"] + "`",
        "",
        "| Clause | Lean root | Inputs and producers | Scope | Proof | Trust | Outcome |",
        "|---|---|---|---|---|---|---|",
    ]
    for row in ledger["rows"]:
        inputs = ", ".join(f"{k} ({v})" for k, v in row["producer_status"].items())
        cells = [
            row["clause_path"],
            row["root_name"] or "unmapped",
            inputs or "—",
            row["declared_scope"],
            row["proof_scope"],
            row["artifact_trust"],
            row["outcome"],
        ]
        lines.append("| " + " | ".join(map(md, cells)) + " |")
    return "\n".join(lines) + "\n"
