"""Optional same-path comparison against an independently chosen source tree."""

from collections import defaultdict

from ._source import _PREFIX


def _group(items, field):
    index = defaultdict(list)
    for item in items:
        index[item[field]].append(item)
    return index


def _changes(before, after):
    """Syntactic deltas only. Token boundaries and literal contents matter."""
    old, new = _group(before["clauses"], "kind"), _group(after["clauses"], "kind")
    for kind in ("ensures", "requires", "reads", "modifies", "recommends", "invariant"):
        lhs = {x["token_hash"]: x for x in old[kind]}
        rhs = {x["token_hash"]: x for x in new[kind]}
        # A missing guarantee, extra assumption or either direction of frame drift.
        if kind not in ("requires", "recommends"):
            for key in sorted(lhs.keys() - rhs.keys()):
                yield "removed", lhs[key]
        if kind not in ("ensures", "invariant"):
            for key in sorted(rhs.keys() - lhs.keys()):
                yield "added", rhs[key]


def compare(reports, previous):
    """Decorate current reports only. A missing or ambiguous match is a coverage gap."""
    by_path = {r["file"]: r for r in reports}
    gaps = []
    for old in previous:
        path = old["file"]
        new = by_path.get(path)
        if not new or old["diagnostics"]:
            reason = "missing current file" if not new else "baseline has parse diagnostics"
            gaps.append(dict(file=path, line=1, message="Cannot compare contracts, " + reason))
            continue
        old_names = _group(old["declarations"], "name")
        new_names = _group(new["declarations"], "name")
        for name, candidates in old_names.items():
            current = new_names.get(name, [])
            if (
                len(current) != 1
                or len(candidates) != 1
                or candidates[0]["kind"] != current[0]["kind"]
            ):
                gaps.append(
                    dict(
                        file=path,
                        line=1,
                        message="Missing, ambiguous or changed declaration kind for " + name,
                    )
                )
                continue
            d = current[0]
            changes = list(_changes(candidates[0], d))
            if not changes:
                continue
            change, first = changes[0]
            anchor = (
                first
                if change == "added"
                else next((c for c in d["clauses"] if c["kind"] == first["kind"]), d["identifier"])
            )
            # Keep deleted clauses in a separate namespace. Their spans are not
            # locations in the file being scanned, even when the paths coincide.
            evidence = [dict(change=kind, source=clause) for kind, clause in changes]
            lang = new["language"]
            new["findings"].append(
                dict(
                    **anchor,
                    rule=_PREFIX[lang] + "-T3",
                    language=lang,
                    declaration=name,
                    declaration_byte=d["anchor"]["span_byte_start"],
                    severity="warning",
                    origin="source_diff",
                    message="Contract syntax changed against the baseline. Review equivalence.",
                    evidence=dict(operation="contract comparison", changes=evidence),
                    related=[],
                    roots=[name],
                    trust_block=False,
                )
            )
        new["findings"].sort(key=lambda x: (x["span_byte_start"], x["rule"]))
    return gaps
