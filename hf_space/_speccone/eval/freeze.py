"""Freeze sampling before inference. These checks do not confer human sign-off."""

from __future__ import annotations

from ..canonical import digest
from ..neurosymbolic.protocol import Invalid


def freeze(rows):
    seen = {}
    ids = set()
    defects = set()
    result = []
    for row in rows:
        required = (
            "id",
            "family",
            "code_lineage",
            "problem",
            "template",
            "split",
            "snapshot_id",
            "claim_id",
            "contract_id",
            "license",
            "release_eligible",
            "reviewers",
            "adjudication",
        )
        if any(x not in row for x in required) or not all(row[x] for x in required):
            raise Invalid("incomplete independent evaluation metadata")
        if row["release_eligible"] is not True or row["split"] not in ("train", "dev", "test"):
            raise Invalid("missing eligibility or unknown split")
        if (
            not isinstance(row["reviewers"], list)
            or len(set(row["reviewers"])) < 2
            or row["adjudication"] not in ("agreed", "arbitrated")
        ):
            raise Invalid("independent labels required")
        if row["id"] in ids:
            raise Invalid("duplicate obligation")
        ids.add(row["id"])
        for k in ("family", "code_lineage", "template", "problem", "snapshot_id", "claim_id"):
            if seen.setdefault((k, row[k]), row["split"]) != row["split"]:
                raise Invalid("split leakage: " + k)
        defect = row.get("defect_id")
        if defect:
            if defect in defects:
                raise Invalid("count each root defect once")
            defects.add(defect)
        result.append(dict(row))
    if not result:
        raise Invalid("empty panel")
    return digest(sorted(result, key=lambda x: x["id"]))


def selective_curve(observations, thresholds):
    """Compare systems at matched coverage. A missing score remains an abstention."""
    records = list(observations)
    if not records:
        raise Invalid("empty evaluation")
    clean = sum(not o["material"] for o in records)
    material = len(records) - clean
    for t in thresholds:
        decided = [
            r
            for r in records
            if r.get("confidence") is not None
            and r["confidence"] >= t
            and r["prediction"] != "REVIEW"
        ]
        clean_decided = sum(not o["material"] for o in decided)
        fp = sum(not o["material"] and o["prediction"] == "BLOCK" for o in decided)
        tp = sum(o["material"] and o["prediction"] == "BLOCK" for o in decided)
        yield dict(
            threshold=t,
            decision_coverage=len(decided) / len(records),
            false_block=fp / clean if clean else None,
            selective_false_block=fp / clean_decided if clean_decided else None,
            recall=tp / material if material else None,
        )
