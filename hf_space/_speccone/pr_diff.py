"""A bounded source review for two checkouts. No Git or project commands."""

from __future__ import annotations

import os
import re
from collections import defaultdict
from urllib.parse import quote

from .diff import compare, scan_snapshot


def _signals(report, targets):
    """Index by affected root and evidence. A file move or new span is not a new risk."""
    indexed = {}
    attached = set()
    for row in report["ledger"]["rows"]:
        root = row["root_name"]
        if not root or (targets and root not in targets):
            continue
        for signal in row["signals"]:
            attached.add(id(signal))
            if signal["severity"] == "note":
                continue
            rule, ev = signal["rule"], signal["evidence"]
            dependency = ev.get("record", signal["declaration"])
            detail = ev.get("field") or ev.get("token") or signal["message"]
            # A forwarding signal becomes critical when an unconditional
            # claim relies on a projection without a known producer.
            forwarded = (
                rule == "S2"
                and row["declared_scope"] == "full"
                and row["producer_status"].get(dependency) == "unlocated"
            )
            blocked = rule == "S0" and dependency in row["trust_violations"]
            kind = "trust_block" if blocked else "forwarded_input" if forwarded else "risk"
            key = (root, rule, dependency, detail, ev.get("target"))
            priority = "P0" if blocked or forwarded or signal["severity"] == "error" else "review"
            if key not in indexed or (priority == "P0" and indexed[key]["priority"] != "P0"):
                indexed[key] = _item(
                    row, signal, kind, dependency, signal["message"], priority, rule
                )
    if not targets:
        # Hygiene also scans files outside all default proof cones.
        for signal in report["findings"]:
            if id(signal) in attached or signal["severity"] == "note":
                continue
            rule = signal["rule"]
            dep = signal["declaration"]
            key = ("", rule, dep, signal["message"], signal["file"] if dep == "<module>" else "")
            priority = "P0" if signal["severity"] == "error" else "review"
            indexed[key] = _item({}, signal, "risk", dep, signal["message"], priority, rule)
    return indexed


def _item(row, location, change, dependency, message, priority="review", rule="diff"):
    return dict(
        root=row.get("root_name") or location.get("declaration", ""),
        claim=row.get("clause_path", ""),
        file=location["file"],
        line=location["line"],
        change=change,
        dependency=dependency,
        summary=message,
        priority=priority,
        rule=rule,
        unknown_reasons=sorted(set(row.get("unresolved", ()))),
    )


def _instance_risks(bindings):
    # Ignore changed offsets, proof digests and successfully replaced instances.
    return {
        (b["target"], b["status"], reason)
        for b in bindings
        if b["status"] != "candidate"
        for reason in ({r for c in b["candidates"] for r in c["reasons"]} or {b["status"]})
    }


def _deltas(data, ledger, targets):
    rows = {r["obligation_id"]: r for r in ledger["rows"]}
    for delta in data["changes"]:
        root, kind = delta["root"], delta["change"]
        if not root or (targets and root not in targets) or len(delta["after"]) != 1:
            continue
        row = rows[delta["after"][0]]
        name = delta.get("assumption", "")
        location = row["artifact_anchor"]
        if kind == "new_input":
            message = "New assumption in the statement"
        elif kind == "disclosure_narrowed":
            location = row["qualifier_span"]
            message = "Claim scope changed from full to " + row["declared_scope"]
        elif kind == "dead_constructor_unlinked":
            producers = delta.get("producers", [])
            if producers:
                location = producers[0]
            message = "New construction has no path to the returned proof"
        elif kind == "instance_changed":
            risks = _instance_risks(delta["new_instances"]) - _instance_risks(
                delta["old_instances"]
            )
            if not risks:
                continue
            message = "Local instance needs review"
            item = _item(row, location, kind, name, message)
            item["unknown_reasons"] += sorted({r for _, _, r in risks})
            yield item
            continue
        else:
            continue
        yield _item(row, location, kind, name, message)


def pr_diff(base_path, head_path, *, targets=None, max_findings=3):
    if type(max_findings) is not int or max_findings < 0:
        raise ValueError("max-findings must be a nonnegative integer")
    selected = {n.strip() for value in targets or () for n in value.split(",")}
    if "" in selected:
        raise ValueError("expected a nonempty theorem name")
    head = scan_snapshot(head_path, extra_roots=selected)
    base = scan_snapshot(base_path, extra_roots=selected or head["headlines"])
    missing = selected - head["headlines"].keys() - base["headlines"].keys()
    if missing:
        raise ValueError("unknown theorem target: " + ", ".join(sorted(missing)))
    data = compare(base["ledger"], head["ledger"])
    old = _signals(base, selected)
    new = _signals(head, selected)
    baseline = {
        (s["rule"], s["declaration"], s["message"], s["severity"]) for s in base["findings"]
    }
    items = {}
    grouped = defaultdict(list)
    for key, item in new.items():
        previous = old.get(key)
        if previous and (previous["priority"] == "P0" or item["priority"] != "P0"):
            continue
        # Deleting the last caller can expose a former dependency as a
        # standalone hygiene finding. Its existing token is still baseline.
        if (
            not key[0]
            and (*key[1:4], "error" if item["priority"] == "P0" else "warning") in baseline
        ):
            continue
        if item["rule"] in {"S1", "S2"}:
            grouped[item["root"], item["dependency"]].append(item)
        else:
            items[key] = item
    for item in _deltas(data, head["ledger"], selected):
        key = item["root"], item["dependency"]
        if item["change"] in {"new_input", "instance_changed"}:
            grouped[key].append(item)
        else:
            items[(*key, item["claim"], item["change"])] = item
    for key, group in grouped.items():
        # One review thread per forwarded input. Prefer the use site to its declaration.
        item = min(group, key=lambda i: (i["priority"], i["rule"] != "S2", i["rule"]))
        for delta in group:
            if delta["rule"] == "diff" and item["priority"] != "P0":
                item["change"] = delta["change"]
                item["unknown_reasons"] = delta["unknown_reasons"]
        items[key] = item
    ordered = sorted(
        items.values(),
        key=lambda i: (
            i["priority"],
            i["change"] != "trust_block",
            i["file"],
            i["line"],
            i["root"],
            i["change"],
            i["dependency"],
            i["summary"],
        ),
    )
    return dict(
        schema="speccone.pr-diff/1",
        base=data["before"],
        head=data["after"],
        total=len(ordered),
        new_p0=sum(i["priority"] == "P0" for i in ordered),
        omitted=max(0, len(ordered) - max_findings),
        findings=ordered[:max_findings],
    )


def _code(value):
    # Quoted code prevents HTML, mentions, links and headings from PR-controlled data.
    value = " ".join(value.split()).replace("`", "′")
    return "`" + (value if len(value) <= 160 else value[:159] + "…") + "`"


def render(report):
    if not report["total"]:
        return "### SpecCone · No new findings"
    lines = [f"### SpecCone · {report['total']} new · {report['new_p0']} P0", ""]
    repo = os.environ.get("GITHUB_REPOSITORY", "")
    sha = os.environ.get("SPECCONE_HEAD_SHA", os.environ.get("GITHUB_SHA", ""))
    prefix = "./"
    if re.fullmatch(r"[\w.-]+/[\w.-]+", repo) and re.fullmatch("[a-f0-9]{40}", sha):
        prefix = f"https://github.com/{repo}/blob/{sha}/"
    for i in report["findings"]:
        path, line = i["file"], i["line"]
        url = prefix + quote(path, safe="/") + f"#L{line}"
        jump = f"[{_code(f'{path}:{line}')}]({url})"
        label = _code(i["root"])
        if i["claim"] and i["claim"] != i["root"]:
            label += " · " + _code(i["claim"])
        if i["dependency"] and i["dependency"] != i["root"]:
            label += " → " + _code(i["dependency"])
        lines.append(f"- **{i['priority']}** {jump} {label} · {_code(i['summary'])}")
        if i["unknown_reasons"]:
            lines.append("  - Unknown · " + _code(", ".join(i["unknown_reasons"])))
    if report["omitted"]:
        lines.extend(["", f"{report['omitted']} more in the full comparison."])
    return "\n".join(lines)
