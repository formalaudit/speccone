"""Single-process paired rerun. Use only the trusted external loaders and eligible pairs."""

import argparse
import collections
import gc
import json
import os
import platform
import signal
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def measure(s, roots, path, mode, expected, corpus):
    from speccone import export_ir, flow
    from speccone.checks import Analyzer
    from speccone.parser import Project

    start = time.perf_counter()
    project = Project(s)
    project.headlines = sorted(roots)
    ir = export_ir.load_export(path, **({} if mode == "baseline" else {"backend": mode}))
    loaded = time.perf_counter()
    if len(ir.tags) != expected["expressions"] or len(ir.decls) != expected["declarations"]:
        raise ValueError("stream count mismatch")
    stats = getattr(ir, "native_stats", {})
    if mode == "native" and (stats["raw_sha256"] != expected["raw_sha256"] or stats["unbound"]):
        raise ValueError("invalid native walk")

    class Expired(Exception):
        pass

    def stop(*_):
        raise Expired()

    raw_hash = flow.Value.__hash__
    original = ir.trace

    def bounded(root, **kwargs):
        cache = {}

        def memo(v):
            key = id(v)
            if key not in cache:
                cache[key] = v, raw_hash(v)
            return cache[key][1]

        prev = signal.signal(signal.SIGALRM, stop)
        try:
            if mode == "baseline":
                flow.Value.__hash__ = memo
            signal.setitimer(signal.ITIMER_REAL, 10)
            return original(root, **kwargs)
        except Expired:
            return dict(
                status="unknown", unknown=["10s trace limit"], result=[], binders=[], edges=[]
            )
        finally:
            signal.setitimer(signal.ITIMER_REAL, 0)
            signal.signal(signal.SIGALRM, prev)
            flow.Value.__hash__ = raw_hash
            cache.clear()

    ir.trace = bounded
    engine = Analyzer(project, ir)
    report = engine.run()
    elapsed = time.perf_counter() - start
    out = {}
    for name in project.headlines:
        k = report["headlines"][name]["kernel"]
        trace = engine.flows.get(name, {})
        reasons = collections.Counter()
        for reason in trace.get("unknown", []):
            kind = reason.split(": ", 1)[-1]
            reasons[
                next(
                    (
                        x
                        for x in (
                            "boundary",
                            "evaluation budget",
                            "unresolved higher-order",
                            "field path",
                            "partial",
                            "opaque",
                            "10s trace limit",
                        )
                        if kind.startswith(x)
                    ),
                    "other",
                )
            ] += 1
        out[name] = dict(
            status=k["status"],
            flow=trace.get("status", "not_requested"),
            reasons=dict(reasons),
            projections=sum(
                e["kind"] == "projection" and bool(e["origins"]) for e in trace.get("edges", [])
            ),
            paths=corpus.sha(
                corpus.dumps(
                    [
                        e
                        for e in trace.get("edges", [])
                        if e["kind"] == "projection" and e["origins"]
                    ]
                )
            ),
            warnings=sorted(
                (x["rule"], x["file"], x["line"])
                for x in report["findings"]
                if x["severity"] in ("warning", "error")
                and (
                    name in x["roots"]
                    or not x["roots"]
                    and x["rule"] == "S0"
                    and x["declaration"] in engine.cones[name][1]
                )
            ),
        )
        if out[name]["status"] != "present" or (roots[name]["flow"] == "not_requested") != (
            out[name]["flow"] == "not_requested"
        ):
            raise ValueError("paired cohort changed")
    return dict(total_s=elapsed, load_s=loaded - start, roots=out, native=stats)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=("baseline", "native", "python"))
    parser.add_argument("output", type=Path)
    parser.add_argument("--only", type=int)
    parser.add_argument(
        "--inventory",
        type=Path,
        required=True,
        help="trusted external inventory with exports.py and paired inputs",
    )
    args = parser.parse_args()
    inventory = args.inventory.resolve(strict=True)
    if not (inventory / "exports.py").is_file():
        parser.error("the inventory requires a trusted exports.py loader")
    sys.path.insert(0, str(inventory))
    import exports as corpus

    sys.path.pop(0)
    if os.environ.get("OMP_NUM_THREADS") != "1":
        parser.error("run with OMP_NUM_THREADS=1")
    if args.mode == "baseline":
        sys.path.insert(0, str(ROOT / ".work/old"))
    else:
        sys.path.insert(0, str(ROOT))
    import speccone

    if args.mode == "baseline":
        wheel = ROOT / "dist/speccone-0.2.0-py3-none-any.whl"
        import zipfile

        assert (
            corpus.fhash(wheel)
            == "498c6119945448edd3a37462a6cb003980f754b5440c561e7fd494990d82ee40"
        )
        with zipfile.ZipFile(wheel) as archive:
            for name in archive.namelist():
                if name.startswith("speccone/") and not name.endswith("/"):
                    assert (ROOT / ".work/old" / name).read_bytes() == archive.read(name)

    assert speccone.__version__ == ("0.2.0" if args.mode == "baseline" else "1.0.0")
    joined = inventory / "JOINED_IR_TRIALS.json"
    assert (
        corpus.fhash(joined) == "dfcc3d66a06c609854caca8303fd5010097b1186fd3b3dfe4185ea690af07228"
    )
    # Use the public root names and trace requests for each pinned source.
    selected = {
        row["source_sha256"]: row["roots"]
        for row in json.loads((ROOT / "benchmarks/paired-090.json").read_bytes())["snapshots"]
    }
    trials = corpus.load(inventory / "IR_TRIALS.json")["trials"]
    entries = corpus.groups(
        corpus.load(inventory / "EXPORT_INVENTORY.json"), lambda r: r["storage_sha256"]
    )
    sources = corpus.bysnap(corpus.CLEAN)
    result = dict(
        mode=args.mode,
        version=speccone.__version__,
        python=platform.python_version(),
        system=platform.platform(),
        snapshots=[],
    )
    with tempfile.TemporaryDirectory() as tmp:
        for item in corpus.load(joined)["snapshots"]:
            i = item["review"]
            if args.only is not None and args.only != i:
                continue
            trial = next(x for x in trials.values() if x["raw_sha256"] == item["raw_sha256"])
            entry = min(
                entries[trial["storage_sha256"]], key=lambda x: ("!" in x["locator"], x["locator"])
            )
            p = corpus.getfile(entry, Path(tmp) / "input.ndjson.gz")
            row = sources[i][0]
            assert (
                corpus.fhash(p) == trial["storage_sha256"]
                and row["lean_content_sha256"] == item["source_sha256"]
            )
            s = corpus.source(row)
            gc.collect()
            rec = measure(s, selected[item["source_sha256"]], p, args.mode, trial, corpus)
            rec.update(
                review=i,
                expressions=item["expressions"],
                storage_sha256=trial["storage_sha256"],
                source_sha256=item["source_sha256"],
                raw_sha256=item["raw_sha256"],
            )
            result["snapshots"].append(rec)
            print(
                i,
                round(rec["total_s"], 3),
                collections.Counter(v["flow"] for v in rec["roots"].values()),
                flush=True,
            )
            args.output.write_text(json.dumps(result, sort_keys=True, indent=1) + "\n")


if __name__ == "__main__":
    main()
