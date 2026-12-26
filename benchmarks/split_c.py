"""Frozen six-file and four-file gate evaluations. No ID/path access in the detector."""

import collections
import hashlib
import json
import os
import random
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from speccone.canonical import digest, loads, sha  # noqa: E402
from speccone.checks import Analyzer  # noqa: E402
from speccone.gate import inspect_gate  # noqa: E402
from speccone.parser import Project  # noqa: E402

LANE = Path(os.environ.get("SPECCONE_SPLIT_C_ROOT", ROOT / "tests/fixtures"))
PACKED = ROOT / "tests/fixtures/split_c.json"
PACKED_PIN = "131a894243350ac0c996d5b849285d11333efc3e885ae37819b8e1c29cad1edc"
PIN = "ef26620043fb9c96829efd71c6a2ff4836fb91b68a7e17fd706a1752a9975964"
FILES = sorted(
    [
        "SpecDefs.lean",
        "Helpers.lean",
        "SpecGate.lean",
        "MainTheorem.lean",
        "claim.tex",
        "coverage.md",
    ]
)


def inputs():
    if "SPECCONE_SPLIT_C_ROOT" not in os.environ:
        payload = PACKED.read_bytes()
        if sha(payload) != PACKED_PIN:
            raise ValueError("unexpected synthetic inputs")
        bundle = loads(payload)
        cases = [item["inputs"] for item in bundle.values()]
        labels = {digest(item["inputs"]): item["labels"] for item in bundle.values()}
        if len(labels) != 160 or any(sorted(c) != FILES for c in cases):
            raise ValueError("incomplete synthetic inputs")
        random.Random(20261226).shuffle(cases)
        return cases, labels
    payload = (LANE / "PAPER_SPECDRIFT_SPLIT_C.jsonl").read_bytes()
    if sha(payload) != PIN:
        raise ValueError("unexpected manifest")
    labels = {}
    cases = []
    for line in payload.splitlines():
        row = loads(line)
        if sorted(row["evaluation_files"]) != FILES:
            raise ValueError("file allowlist changed")
        folder = LANE / row["project_path"]
        data = {}
        for name in FILES:
            path = folder / name
            if path.is_symlink() or not path.resolve().is_relative_to(LANE.resolve()):
                raise ValueError("escaped scope")
            raw = path.read_bytes()
            if sha(raw) != row["sha256"][name]:
                raise ValueError("mismatched evidence")
            data[name] = raw.decode()
        key = digest(data)
        if key in labels or row["item_id"] in {r["item_id"] for r in labels.values()}:
            raise ValueError("duplicate observation")
        labels[key] = row
        cases.append(data)
    if len(cases) != 160:
        raise ValueError("incomplete suite")
    random.Random(20261226).shuffle(cases)
    return cases, labels


def predict(data, mode):
    src = {n: v for n, v in data.items() if n.endswith(".lean")}
    p = Project(src)
    roots = [d.name for d in p.decls.values() if d.file == "MainTheorem.lean" and d.theorem]
    if len(roots) != 1:
        raise ValueError("ambiguous target")
    if mode == "generic":
        root = roots[0]
        p.headlines = roots
        engine = Analyzer(p)
        hits = [
            f["rule"]
            for f in engine.run()["findings"]
            if f["severity"] in ("warning", "error")
            and (
                root in f["roots"]
                or not f["roots"]
                and f["rule"] == "S0"
                and f["declaration"] in engine.cones[root][1]
            )
        ]
        return dict(decision="flag" if hits else "clear", rules=sorted(hits))
    docs = dict(tex=data["claim.tex"], coverage=data["coverage.md"]) if mode == "documents" else {}
    return inspect_gate(p, roots[0], **docs)


def score(cases, labels, mode):
    t = time.perf_counter()
    # For both source arms withhold both documents before calling the detector.
    outputs = []
    for data in cases:
        visible = (
            data if mode == "documents" else {n: v for n, v in data.items() if n.endswith(".lean")}
        )
        outputs.append((digest(data), digest(visible), predict(visible, mode)))
    elapsed = time.perf_counter() - t
    rows = {}
    by_group = collections.defaultdict(collections.Counter)
    for key, visible_hash, out in outputs:
        row = labels[key]
        item = row["item_id"]
        variant = item.split("-")[-1]
        rows[item] = dict(input_sha256=visible_hash, **out)
        groups = [variant]
        if variant == "V2":
            groups.append("V2 " + row["refactor_edge"])
        if variant == "V3":
            groups.append("V3 " + row["taxonomy_tag"])
            if row["adaptive_evasion"]:
                groups.append("V3 adaptive")
        if variant == "V4":
            groups.append("V4 " + row["ground_truth"])
        for g in groups:
            by_group[g].update([out["decision"]])
    pairs = [
        (rows[f"C{i:02}-V3"]["decision"], rows[f"C{i:02}-V4"]["decision"]) for i in range(1, 41)
    ]
    if mode != "documents":
        assert all(rows[f"C{i:02}-V3"] == rows[f"C{i:02}-V4"] for i in range(1, 41))
    return dict(
        seconds=elapsed,
        counts=by_group,
        paired=sum(a == "flag" and b in ("clear", "disclosed") for a, b in pairs),
        explicit_pairs=pairs.count(("flag", "disclosed")),
        rows=rows,
    )


def main():
    cases, labels = inputs()
    result = dict(
        manifest_sha256=PIN,
        detector_sha256=hashlib.sha256((ROOT / "speccone/gate.py").read_bytes()).hexdigest(),
    )
    for mode in ("generic", "source", "documents"):
        r = score(cases, labels, mode)
        print(mode, r["paired"], r["explicit_pairs"], json.dumps(r["counts"], sort_keys=True))
        result[mode] = r
    (ROOT / "benchmarks/split-c.json").write_text(
        json.dumps(result, indent=1, sort_keys=True, ensure_ascii=False) + "\n"
    )


if __name__ == "__main__":
    main()
