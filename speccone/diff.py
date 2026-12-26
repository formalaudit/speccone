"""Compare evidence, including open inputs which survive a change of disclosure."""

from __future__ import annotations

from collections import Counter, defaultdict
from pathlib import Path

from .checks import scan
from .obligation_match import matches


def _key(row):
    return row["clause_path"], row["root_name"] or "", row["direction"]


def _index(ledger, renames=None):
    by = defaultdict(list)
    for r in ledger["rows"]:
        clause, root, direction = _key(r)
        name = (renames or {}).get(root, root)
        if r["document_role"] == "source_only" and clause == root:
            clause = name
        by[clause, name, direction].append(r)
    return by


def _fields(row):
    return {
        a["name"]: sorted(
            {u["evidence"]["field"] for u in a["uses"]}
            | {p["field"] for b in a.get("instance_bindings", ()) for p in b["projections"]}
        )
        for a in row["assumption_tree"]
    }


def _instances(row, name):
    # Disconnected instances do not constitute a change to this input.
    return [
        dict(target=b["target"], status=b["status"], candidates=b["candidates"])
        for b in row.get("local_instances", {}).get(name, ())
    ]


def _parameters(row):
    args = (row.get("source_statement") or {}).get("inputs")
    if args is None:
        return None
    return Counter((a["name"], a["kind"], " ".join(a["domain"])) for a in args)


def _parameter_delta(inputs):
    return [dict(name=n, kind=k, domain=d) for n, k, d in inputs.elements()]


def compare(old, new, *, renames=None):
    if renames is None:
        renames = {}
    if not isinstance(renames, dict) or any(
        not isinstance(x, str) or not x.strip() for x in (*renames, *renames.values())
    ):
        raise ValueError("expected an approved old-to-new root map")
    names = {r["root_name"] for r in old["rows"] if r["root_name"]}
    targets = {r["root_name"] for r in new["rows"] if r["root_name"]}
    if (
        not set(renames) <= names
        or not set(renames.values()) <= targets
        or len({renames.get(n, n) for n in names}) != len(names)
    ):
        raise ValueError("unknown or colliding root mapping")
    left, right = _index(old, renames), _index(new)
    existing = {(p["record"], p["name"]) for p in old.get("source_constructors", ())}
    introduced = defaultdict(list)
    for candidate in new.get("source_constructors", ()):
        if (candidate["record"], candidate["name"]) not in existing:
            introduced[candidate["record"]].append(candidate)
    changes = []
    for key in sorted(left.keys() | right.keys()):
        a, b = left[key], right[key]
        record = dict(
            clause=key[0],
            root=key[1],
            direction=key[2],
            previous_root=a[0]["root_name"] if a else None,
            before=[r["obligation_id"] for r in a],
            after=[r["obligation_id"] for r in b],
        )
        if len(a) != 1 or len(b) != 1:
            changes.append(
                dict(record, change="added" if not a else "removed" if not b else "ambiguous")
            )
            continue
        a, b = a[0], b[0]
        old_fields, new_fields = _fields(a), _fields(b)
        narrowed = a["declared_scope"] == "full" and b["declared_scope"] in ("reduction", "partial")
        target = b.get("disclosure_candidate") or {}
        added_trust = sorted(set(b["trust_violations"]) - set(a["trust_violations"]))
        evidence = dict(
            record,
            new_trust_violations=added_trust,
            old_fields=old_fields,
            environment_changed=any(
                old["pins"][k] != new["pins"][k] for k in ("toolchain_hash", "dependency_lock_hash")
            ),
            root_renamed=a["root_name"] != b["root_name"],
            new_fields=new_fields,
            proof_changed=a.get("proof_closure_digest") != b.get("proof_closure_digest"),
            proof_closure_changed=a.get("proof_closure_digest") != b.get("proof_closure_digest"),
            root_proof_changed=(a.get("proof_digest"), a.get("source_root_proof_hash"))
            != (b.get("proof_digest"), b.get("source_root_proof_hash")),
            before_proof_closure=a.get("proof_closure_digest"),
            after_proof_closure=b.get("proof_closure_digest"),
            previous_projection=a.get("result_projection"),
            type_changed=a.get("source_type_hash") != b.get("source_type_hash"),
            definitions_changed=a.get("source_closure_hash") != b.get("source_closure_hash"),
            disclosure_changed=(
                a["disclosure_quote"] != b["disclosure_quote"]
                or a["declared_scope"] != b["declared_scope"]
            ),
            statement_changed=a["quote"] != b["quote"] and a["document_role"] != "source_only",
            shared_group_changed=a["shared_group"] != b["shared_group"],
            producers_changed=a["producer_status"] != b["producer_status"],
            field_uses_changed=old_fields != new_fields,
            from_scope=a["declared_scope"],
            to_scope=b["declared_scope"],
            trust=[a["artifact_trust"], b["artifact_trust"]],
            outcomes=[a["outcome"], b["outcome"]],
        )
        old_params, new_params = _parameters(a), _parameters(b)
        if old_params is not None and new_params is not None:
            evidence.update(
                parameters_added=_parameter_delta(new_params - old_params),
                parameters_removed=_parameter_delta(old_params - new_params),
            )
        if a.get("proof_digest") and b.get("proof_digest"):
            evidence.update(
                exported_proof_changed=a.get("export_proof_closure_digest")
                != b.get("export_proof_closure_digest"),
                exported_type_changed=a["type_digest"] != b["type_digest"],
                exported_definitions_changed=a["def_closure_digest"] != b["def_closure_digest"],
            )
        start = len(changes)
        for name in sorted(old_fields.keys() | new_fields.keys()):
            old_instances, new_instances = _instances(a, name), _instances(b, name)
            drift = old_instances != new_instances
            producers = [p for p in b.get("reachable_producers", []) if p["record"] == name]
            # Keep the removal decision separate from helpers outside the root cone.
            reachable = {p["name"] for p in producers}
            disconnected = [
                dict(p, callers=[], reachable=False)
                for p in introduced[name]
                if name in old_fields
                and not (old_instances or new_instances)
                and p["name"] not in reachable
            ]
            path = b.get("result_projection")
            linked = [
                p
                for p in producers
                if path
                and p["name"] == path.get("producer")
                and matches(a, b, name, old_fields.get(name, []), path)
            ]
            if name not in old_fields:
                delta = "new_input"
            elif drift and name in new_fields:
                delta = "instance_changed"
            elif name not in new_fields:
                if b["artifact_trust"] == "TRUST_BLOCK":
                    delta = "trust_block"
                elif linked and (
                    evidence["environment_changed"] or evidence["shared_group_changed"]
                ):
                    delta = "scope_changed"
                elif linked and all(
                    r.get("kernel_status") == "unavailable" or r.get("kernel_result_projection")
                    for r in (a, b)
                ):
                    delta = "constructor_repair"
                    producers = linked
                elif linked:
                    delta = "export_discharge_unknown"
                elif producers:
                    delta = "dead_constructor_unlinked"
                else:
                    delta = "removed_unresolved"
            elif (
                producers
                and introduced[name]
                and not (old_instances or new_instances)
                and not linked
                and not (path and path.get("producer"))
            ):
                delta = "dead_constructor_unlinked"
            elif narrowed and target.get("name") == name:
                delta = "disclosure_narrowed"
            elif b["declared_scope"] == "full":
                delta = "still_undisclosed"
            else:
                delta = "still_conditional"
            if delta == "constructor_repair":
                decision = "REPAIR_CANDIDATE"
            elif delta == "disclosure_narrowed":
                decision = "NARROWING_CANDIDATE"
            elif delta == "scope_changed":
                decision = "SCOPE_CHANGED"
            elif delta in (
                "dead_constructor_unlinked",
                "new_input",
                "still_undisclosed",
                "instance_changed",
            ):
                decision = "HIDDEN_INPUT_REVIEW"
            elif delta == "trust_block":
                decision = "TRUST_BLOCK"
            else:
                decision = "UNKNOWN"
            changes.append(
                dict(
                    evidence,
                    decision=decision,
                    assumption=name,
                    change=delta,
                    **(
                        dict(
                            instances_changed=drift,
                            old_instances=old_instances,
                            new_instances=new_instances,
                        )
                        if old_instances or new_instances
                        else {}
                    ),
                    producers=producers,
                    result_projection=path,
                    kernel_result_projection=b.get("kernel_result_projection"),
                    severity="warning"
                    if delta in ("dead_constructor_unlinked", "instance_changed")
                    else "note",
                )
            )
            if disconnected:
                changes.append(
                    dict(
                        changes[-1],
                        change="dead_constructor_unlinked",
                        severity="warning",
                        decision="HIDDEN_INPUT_REVIEW",
                        producers=disconnected,
                        result_projection=None,
                        kernel_result_projection=None,
                    )
                )
        if narrowed and not any(c["change"] == "disclosure_narrowed" for c in changes[start:]):
            changes.append(
                dict(
                    evidence,
                    change="disclosure_narrowed",
                    decision="NARROWING_CANDIDATE",
                    assumption=target.get("name", ""),
                    basis=target.get("basis", "clause"),
                    severity="note",
                )
            )
        if added_trust and not any(c["change"] == "trust_block" for c in changes[start:]):
            changes.append(
                dict(
                    evidence,
                    change="trust_block",
                    decision="TRUST_BLOCK",
                    severity="error",
                    dependencies=added_trust,
                )
            )
        if len(changes) == start:
            changed = any(v for k, v in evidence.items() if k.endswith("_changed"))
            changes.append(
                dict(
                    evidence,
                    change="changed"
                    if changed or evidence["trust"][0] != evidence["trust"][1]
                    else "unchanged",
                )
            )
    return dict(
        schema="speccone.diff/2",
        before=old["snapshot_id"],
        after=new["snapshot_id"],
        changes=changes,
        renames=renames,
    )


def scan_snapshot(path, *, export=None, mapping=None, tex=None, extra_roots=()):
    root = Path(path).absolute()

    def optional(name):
        f = root / name
        if f.is_file():
            if f.is_symlink() or not f.resolve().is_relative_to(root.resolve()):
                raise ValueError("escaped default companion")
            return f
        return None

    return scan(
        root,
        export=Path(export) if export else None,
        extra_roots=extra_roots,
        mapping=mapping or optional("speccone.json"),
        tex=tex or optional("paper/main.tex"),
    )


def snapshot(path, *, export=None, mapping=None, tex=None):
    return scan_snapshot(path, export=export, mapping=mapping, tex=tex)["ledger"]


def diff(
    before,
    after,
    *,
    old_export=None,
    new_export=None,
    old_map=None,
    new_map=None,
    old_tex=None,
    new_tex=None,
    renames=None,
):
    if isinstance(renames, (str, Path)):
        from .canonical import loads
        from .parser import excluded_path

        path = Path(renames)
        if excluded_path(path):
            raise ValueError("excluded rename file")
        renames = loads(path.read_bytes())
    return compare(
        snapshot(before, export=old_export, mapping=old_map, tex=old_tex),
        snapshot(after, export=new_export, mapping=new_map, tex=new_tex),
        renames=renames,
    )


def render(data):
    lines = [
        "What Changed in the Proof?",
        f"{data['before'][:12]} → {data['after'][:12]}",
        (
            "Source + export comparison"
            if any("exported_proof_changed" in x for x in data["changes"])
            else "Source comparison"
        )
        + " · constructor use is a candidate · no kernel replay",
    ]
    for x in data["changes"]:
        name = x.get("assumption", "")
        fields = x.get("old_fields", {}).get(name, []) or x.get("new_fields", {}).get(name, [])
        if fields:
            name += "." + ", ".join(fields)
        lines.append(f"{x['root'] or x['clause']}  {name}  {x['change']}")
        if x.get("instances_changed"):
            for side in ("old", "new"):
                for binding in x[side + "_instances"]:
                    lines.append(f"  {side} [{binding['target']}] {binding['status']}")
                    for item in binding["candidates"]:
                        issues = ", ".join(item["reasons"]) or "candidate"
                        lines.append(f"    {item['name']} {item['file']}:{item['line']} ({issues})")
        for producer in x.get("producers", []):
            relation = "via" if x["change"] == "constructor_repair" else "unlinked"
            lines.append(f"  {relation} {producer['name']}  {producer['file']}:{producer['line']}")
        if "trust" in x:
            updated = [
                k.removesuffix("_changed") for k, v in x.items() if k.endswith("_changed") and v
            ]
            lines.append(
                "  "
                + (", ".join(updated) + " changed" if updated else "same source and disclosure")
                + " · "
                + " → ".join(x["outcomes"])
            )
    return "\n".join(lines) + "\n"
