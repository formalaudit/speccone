"""One warm-up and 30 timed CLI processes. Check every file and headline separately."""

import json
import math
import os
import platform
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def run(repo, count, times):
    (repo / "Main.lean").write_text(
        "".join(f"theorem step{i} (n : Nat) : n = n := rfl\n" for i in range(count))
    )
    tex = repo / "claim.tex"
    tex.write_text(
        r"\begin{theorem}\label{thm:step0} Each natural number equals itself.\end{theorem}"
    )
    cmd = [sys.executable, "-m", "speccone", "scan", str(repo), "--tex", str(tex), "--format"]

    def invoke(fmt):
        start = time.perf_counter()
        data = subprocess.check_output(cmd + [fmt], cwd=ROOT)
        return (time.perf_counter() - start) * 1000, json.loads(data)

    durations = []
    for _ in range(times):
        elapsed, out = invoke("sarif")
        assert out["version"] == "2.1.0"
        durations.append(elapsed)
    _, report = invoke("json")
    assert (
        report["files"] == 1
        and report["declarations"] == count
        and len(report["headlines"]) == count
    )
    assert len(report["coverage"]) == 1
    return durations


if __name__ == "__main__":
    if os.environ.get("OMP_NUM_THREADS") != "1":
        raise SystemExit("set OMP_NUM_THREADS=1")
    with tempfile.TemporaryDirectory(dir="/tmp") as tmp:
        first, *samples = run(Path(tmp), 100, 31)
        (thousand,) = run(Path(tmp), 1000, 1)
        data = dict(
            python=platform.python_version(),
            system=platform.platform(),
            first_ms=first,
            samples_ms=samples,
            p95_ms=sorted(samples)[math.ceil(0.95 * len(samples)) - 1],
            thousand_ms=thousand,
        )
        print(data)
        (ROOT / "benchmarks/latency.json").write_text(json.dumps(data, indent=1) + "\n")
