"""Score a separately labelled panel of revision pairs under one review budget."""

from __future__ import annotations

import math
import re
from collections import defaultdict

from ..canonical import digest, loads
from ..parser import excluded_path

DECISIONS = ("REPAIR_CANDIDATE", "NARROWING_CANDIDATE", "HIDDEN_INPUT_REVIEW", "SCOPE_CHANGED")
KINDS = ("real", "semi_synthetic", "synthetic")


def _index(rows):
    out = {}
    for row in rows:
        key = row["id"]
        if not isinstance(key, str) or not key.strip() or key in out:
            raise ValueError("duplicate or missing pair")
        out[key] = row
    if not out:
        raise ValueError("empty panel")
    return out


def _valid_time(value):
    return type(value) in (int, float) and math.isfinite(value) and value >= 0


def score_pairs(manifest, labels, predictions, budget, split):
    """The operator protects the manifest and label digest before accepting predictions."""
    if (
        manifest["schema"] != "speccone.pairs/1"
        or manifest["labels_sha256"] != digest(labels)
        or manifest["budget_sha256"] != digest(budget)
        or not _valid_time(budget["minutes_per_item"])
    ):
        raise ValueError("wrong labels, schema or review budget")
    rows = _index(manifest["items"])
    truth = _index(labels)
    votes = _index(predictions)
    ids = {k for k, v in rows.items() if v["split"] == split}
    if rows.keys() != truth.keys() or votes.keys() != ids:
        raise ValueError("incomplete or extra observations")
    seen = {}
    panels = defaultdict(list)
    for key, row in rows.items():
        if (
            row["kind"] not in KINDS
            or row["split"] not in ("train", "dev", "holdout")
            or row["authorized"] is not True
            or any(
                not isinstance(row[k], str) or not row[k].strip()
                for k in (
                    "family",
                    "lineage",
                    "clause",
                    "direction",
                    "provenance",
                    "policy_version",
                )
            )
            or not isinstance(row["allowed_inputs"], list)
            or any(type(row[k]) is not bool for k in ("source_available", "proof_available"))
        ):
            raise ValueError("ineligible revision")
        for k in ("family", "lineage", "before", "after"):
            value = row[k]
            dimension = k
            if k in ("before", "after"):
                dimension = "snapshot"
                if not re.fullmatch("[0-9a-f]{64}", value):
                    raise ValueError("missing content digest")
            if seen.setdefault((dimension, value), row["split"]) != row["split"]:
                raise ValueError("split leakage")
        pin = digest(row)
        if truth[key]["input_sha256"] != pin or truth[key]["decision"] not in DECISIONS:
            raise ValueError("unbound label")
        if key not in ids:
            continue
        prediction = votes[key]
        mins = prediction["review_minutes"]
        if (
            prediction["input_sha256"] != pin
            or prediction["decision"] not in (*DECISIONS, "UNKNOWN")
            or not _valid_time(mins)
            or mins > budget["minutes_per_item"]
        ):
            raise ValueError("unbound prediction or budget exceeded")
        panels[row["kind"]].append((truth[key]["decision"], prediction["decision"], mins))
    return dict(
        panel_sha256=digest(manifest),
        split_sha256=digest(sorted(ids)),
        budget_sha256=digest(budget),
        split=split,
        results={k: metrics(v) for k, v in panels.items()},
    )


def metrics(rows):
    reasons = {}

    def ratio(k, num, den, why):
        if den:
            return num / den
        reasons[k] = why
        return None

    per_class = {}
    for label in DECISIONS:
        tp = sum(a == b == label for a, b, _ in rows)
        actual = sum(a == label for a, _, _ in rows)
        called = sum(b == label for _, b, _ in rows)
        per_class[label] = dict(
            n=actual,
            calls=called,
            correct=tp,
            precision=ratio(label + ".precision", tp, called, "no predictions"),
            recall=ratio(label + ".recall", tp, actual, "no labelled examples"),
            f1=ratio(label + ".f1", 2 * tp, actual + called, "absent from labels and predictions"),
        )
    repairs = per_class[DECISIONS[0]]
    values = [v["f1"] for v in per_class.values() if v["f1"] is not None]
    correct = sum(v["correct"] for v in per_class.values())
    return dict(
        n=len(rows),
        correct=correct,
        by_decision=per_class,
        macro_f1=ratio("macro_f1", sum(values), len(values), "no represented classes"),
        abstention_rate=sum(b == "UNKNOWN" for _, b, _ in rows) / len(rows),
        false_repair_rate=ratio(
            "false_repair_rate",
            repairs["calls"] - repairs["correct"],
            len(rows) - repairs["n"],
            "no non-repairs",
        ),
        minutes_per_correct_review=ratio(
            "minutes_per_correct_review",
            sum(t for _, _, t in rows),
            correct,
            "no correct decisions",
        ),
        undefined=reasons,
    )


def evaluate(args):
    def read(path):
        if excluded_path(path):
            raise ValueError("excluded evaluation file")
        return loads(path.read_bytes())

    return score_pairs(
        read(args.manifest),
        read(args.labels),
        read(args.predictions),
        read(args.budget),
        args.split,
    )
