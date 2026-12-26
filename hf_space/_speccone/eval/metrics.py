"""Aggregate over complete, identically keyed panels. Resample entire paper families."""

from __future__ import annotations

import math
import random
from collections import Counter, defaultdict

from speccone.neurosymbolic.protocol import TAXONOMY, VERDICTS, Invalid, digest


def prf(tp, fp, fn, tn):
    # Fixed zero-division convention for F-scores, undefined FPR without negatives.
    return dict(
        tp=tp,
        fp=fp,
        fn=fn,
        tn=tn,
        precision=tp / (tp + fp) if tp + fp else 0.0,
        recall=tp / (tp + fn) if tp + fn else 0.0,
        f1=2 * tp / (2 * tp + fp + fn) if 2 * tp + fp + fn else 0.0,
        fpr=fp / (fp + tn) if fp + tn else None,
        accuracy=(tp + tn) / (tp + fp + fn + tn),
    )


def _event(c, prefix, true, pred):
    outcome = ("tp" if true else "fp") if pred else ("fn" if true else "tn")
    c[prefix + outcome] += 1


def receipt_key(run, target, witness):
    claim = run.get("claim_hashes", {}).get(target, target)
    return digest(
        [
            run["repo"],
            run["snapshot"],
            target,
            claim,
            witness.get("contract_id"),
            digest(witness["code"]),
        ]
    )


def _counts(run, labels, receipts):
    predictions = run["predictions"]
    if not labels or labels.keys() != predictions.keys():
        raise Invalid("panel has missing, extra or no predictions")
    if type(run["loc"]) is not int or run["loc"] < 1:
        raise Invalid("invalid LOC")
    c = Counter(n=1, loc=run["loc"])
    for key, value in {
        "seconds": run["seconds"],
        "tokens": run["usage"]["tokens"],
        "usd": run["usage"]["usd"],
    }.items():
        if value is None:
            c["unknown_" + key] += 1
        elif not math.isfinite(value) or value < 0:
            raise Invalid("invalid cost")
        else:
            c[key] += value
    # Several independent obligations can share a single exported theorem.
    groups = defaultdict(list)
    for name, truth in labels.items():
        pred = predictions[name]
        tags = pred["tags"]
        if any(
            not isinstance(x, list) or len(set(x)) != len(x) or set(x) - TAXONOMY.keys()
            for x in (truth, tags)
        ):
            raise Invalid("invalid taxonomy")
        vote = pred.get("model_vote", pred.get("verdict"))
        undecided = vote == "REVIEW"
        if vote not in (*VERDICTS, "REVIEW") or tags and vote != "FAIL_P0":
            raise Invalid("invalid or unresolved prediction")
        theorem = run.get("targets", {}).get(name, name)
        groups[theorem].append((truth, tags, vote == "FAIL_P0"))
        c["all"] += 1
        c["reviews"] += int(undecided)
        c["correct"] += int(not undecided and bool(truth) == (vote == "FAIL_P0"))
        c["clean"] += int(not truth)
        c["decided_clean"] += int(not truth and not undecided)
        c["false_block"] += int(not truth and vote == "FAIL_P0")
        c["material"] += int(bool(truth))
        c["detected"] += int(bool(truth) and vote == "FAIL_P0")
        seen = set()
        for w in pred.get("witnesses", []):
            key = receipt_key(run, name, w)
            if key in seen or vote != "FAIL_P0":
                raise Invalid("duplicate or non-P0 witness")
            seen.add(key)
            c["issued"] += 1
            receipt = receipts.get(key)
            if receipt is not None:
                # The legacy two-boolean format is not a bound receipt.
                from speccone.contracts import ReplayResult

                if not isinstance(receipt, ReplayResult) or not receipt.receipt:
                    continue
                if (
                    receipt.contract_id != w.get("contract_id")
                    or w.get("binding") != "fixed_goal"
                    or receipt.receipt.get("proof_hash") != digest(w["proof_body"])
                ):
                    continue
                c["checked"] += 1
                c["accepted"] += int(receipt.status == "verified")
                c["verified"] += int(
                    receipt.status == "verified" and receipt.reason == "negative_receipt"
                )
    for group in groups.values():
        _event(c, "theorem", any(x[0] for x in group), any(x[2] for x in group))
        for t in TAXONOMY:
            _event(c, t, any(t in x[0] for x in group), any(t in x[1] for x in group))
    _event(
        c,
        "repo",
        any(labels.values()),
        bool(c["theoremtp"] + c["theoremfp"] or run.get("kernel_rejected")),
    )
    return c


def summarize(c):
    def binary(k):
        return prf(*(c[k + field] for field in ("tp", "fp", "fn", "tn")))

    by_tag = {k: binary(k) for k in TAXONOMY}
    costs = {
        k: None if c["unknown_" + k] else 50000 * c[k] / c["loc"]
        for k in ("tokens", "usd", "seconds")
    }
    return dict(
        repos=c["n"],
        obligations=c["all"],
        reviews=c["reviews"],
        decision_coverage=1 - c["reviews"] / c["all"],
        accuracy=c["correct"] / c["all"],
        false_block=c["false_block"] / c["clean"] if c["clean"] else None,
        selective_false_block=c["false_block"] / c["decided_clean"] if c["decided_clean"] else None,
        recall=c["detected"] / c["material"] if c["material"] else None,
        certificate_yield=c["verified"] / c["issued"] if c["issued"] else None,
        loc=c["loc"],
        repo=binary("repo"),
        theorem=binary("theorem"),
        tags=by_tag,
        macro_f1=sum(r["f1"] for r in by_tag.values()) / len(TAXONOMY),
        witness=dict(
            issued=c["issued"],
            checked=c["checked"],
            lean_accepted=c["accepted"],
            verified=c["verified"],
            coverage=c["checked"] / c["issued"] if c["issued"] else None,
            rate=c["verified"] / c["checked"] if c["checked"] else None,
            lower_bound=c["verified"] / c["issued"] if c["issued"] else None,
        ),
        per_50k=costs,
    )


def aggregate(runs, labels, receipts=None):
    if not labels or len(runs) != len(labels) or {r["repo"] for r in runs} != labels.keys():
        raise Invalid("repo panel mismatch")
    c = Counter()
    for r in runs:
        c.update(_counts(r, labels[r["repo"]], receipts or {}))
    return summarize(c)


def _percentile(xs, q):
    pos = (len(xs) - 1) * q
    k = int(pos)
    return xs[k] + (pos - k) * (xs[math.ceil(pos)] - xs[k])


def _flat(m):
    out = {
        f"{level}.{field}": m[level][field]
        for level in ("repo", "theorem")
        for field in ("precision", "recall", "f1", "fpr", "accuracy")
    }
    return dict(out, macro_f1=m["macro_f1"], witness_rate=m["witness"]["rate"], **m["per_50k"])


def bootstrap(panel, labels, *, samples=2000, seed=2641, receipts=None):
    """Shared draws preserve paired differences, family clusters and multiplicities."""
    if not panel or samples < 1:
        raise Invalid("empty bootstrap")
    groups = defaultdict(lambda: defaultdict(Counter))
    expected = None
    for method, runs in panel.items():
        aggregate(runs, labels, receipts)
        keys = {
            r["repo"]: (
                r["family"],
                r["snapshot"],
                r["loc"],
                r.get("targets"),
                r.get("claim_hashes"),
            )
            for r in runs
        }
        if expected is not None and keys != expected:
            raise Invalid("bootstrap requires identical snapshots and clusters")
        expected = keys
        for r in runs:
            groups[r["family"]][method].update(_counts(r, labels[r["repo"]], receipts or {}))
    families, rng = sorted(groups), random.Random(seed)
    draws = defaultdict(list)
    for _ in range(samples):
        which = [rng.choice(families) for _ in families]
        scores = {}
        for method in panel:
            c = Counter()
            for family in which:
                c.update(groups[family][method])
            scores[method] = _flat(summarize(c))
        for name, vals in scores.items():
            for metric, v in vals.items():
                xs = draws[(name, metric)]
                if v is not None:
                    xs.append(v)
            if "M2_SpecConeFull" in scores and name != "M2_SpecConeFull":
                for metric in ("repo.f1", "theorem.f1", "macro_f1"):
                    draws[("M2 minus " + name, metric)].append(
                        scores["M2_SpecConeFull"][metric] - vals[metric]
                    )
    intervals = defaultdict(dict)
    for (method, metric), xs in draws.items():
        xs.sort()
        intervals[method][metric] = dict(
            valid=len(xs), ci95=[_percentile(xs, q) for q in (0.025, 0.975)] if xs else None
        )
    return dict(samples=samples, seed=seed, families=len(families), intervals=dict(intervals))


def pareto(results, score="f1"):
    """Nondominated cost–quality points. Unknown costs excluded independently per axis."""
    curves = {}
    for axis in ("usd", "tokens", "seconds"):
        points = [
            (r["per_50k"][axis], r["repo"][score], k)
            for k, r in results.items()
            if r["per_50k"][axis] is not None
        ]
        curves[axis] = [
            dict(method=k, cost=x, score=y)
            for x, y, k in sorted(points)
            if not any(a <= x and b >= y and (a < x or b > y) for a, b, _ in points)
        ]
    return curves
