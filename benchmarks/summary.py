"""Check the paired comparison and emit its exact denominators and elapsed times."""

import json
from collections import Counter
from pathlib import Path

folder = Path(__file__).parent


def summarize(filename):
    snapshots = json.loads((folder / filename).read_text())["snapshots"]
    roots = {(s["review"], name): r for s in snapshots for name, r in s["roots"].items()}
    expr = sum(s["expressions"] for s in snapshots)
    wall = sum(s["total_s"] for s in snapshots)
    proc = sum(s["native"].get("wall_s", 0) for s in snapshots)
    counts = Counter(r["flow"] for r in roots.values())
    reasons = Counter(k for r in roots.values() for k in r["reasons"])
    assert len(snapshots) == 23 and len(roots) == 126 and expr == 116308735
    print(filename, counts, reasons)
    print("Projection events", sum(r["projections"] for r in roots.values()))
    print("Total", wall, "load", sum(s["load_s"] for s in snapshots), "rate", expr / wall)
    if proc:
        census = folder / "census.json"
        trials = json.loads(census.read_text())["trials"]
        keys = (
            "expressions declarations scoped_visits scoped_bvars unbound max_depth "
            "direct_projections named_projections bound_paths reverse_ctor_edges "
            "result_producers boxed recursor_refs choice_refs raw_bytes raw_sha256"
        ).split()
        assert all(
            s["native"][k] == trials[s["storage_sha256"]][k] for s in snapshots for k in keys
        )
        print("Native wall", proc, "rate", expr / proc)
        print(
            {
                k: sum(s["native"][k] for s in snapshots)
                for k in (
                    "parse_s",
                    "walk_s",
                    "bound_paths",
                    "reverse_ctor_edges",
                    "unbound",
                    "declarations",
                )
            }
        )
    return (
        roots,
        wall,
        [
            (s["review"], s["raw_sha256"], s["storage_sha256"], s["source_sha256"])
            for s in snapshots
        ],
    )


if __name__ == "__main__":
    old, t, old_pins = summarize("paired-020.json")
    new, u, new_pins = summarize("paired-090.json")
    assert old.keys() == new.keys() and old_pins == new_pins
    print(
        "Speedup",
        t / u,
        "differences",
        Counter(k for n in old for k in old[n] if old[n][k] != new[n][k]),
    )
    assert old == new, "different root observations"
