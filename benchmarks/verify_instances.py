"""Compile the repository's own Lean 4.36 fixtures, export and compare their proof cones.

Run explicitly with python benchmarks/verify_instances.py. No third-party
project is opened, no exporter is downloaded and no build occurs in the checkout.
"""

import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from time import perf_counter

ROOT = Path(__file__).resolve().parents[1]
FIX = ROOT / "tests/fixtures/typeclasses"


def prepare(dest, case):
    source = FIX / ("adversarial" if case == "adversarial" else "clean")
    shutil.copytree(source, dest)
    if case not in ("adversarial", "clean"):
        shutil.copyfile(FIX / f"variants/{case}.lean", dest / "Proofs.lean")
    (dest / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n")
    (dest / "lakefile.toml").write_text(
        'name = "audit"\n'
        + "".join(f'[[lean_lib]]\nname = "{p.stem}"\n' for p in sorted(dest.glob("*.lean")))
    )


def run(*args, backend="auto"):
    env = dict(os.environ, SPECCONE_IR_BACKEND=backend)
    call = [sys.executable, "-m", "speccone", *map(str, args)]
    t = perf_counter()
    report = json.loads(subprocess.check_output(call, cwd=ROOT, env=env))
    return report, round(perf_counter() - t, 3)


def check(base, case, exporter):
    dest = base / case
    prepare(dest, case)
    args = [
        "scan",
        dest,
        "--export",
        "auto",
        "--strict-export",
        "--lean4export-bin",
        exporter,
        "--export-cache",
        base / "cache",
    ]
    result, elapsed = run(*args)
    cached, elapsed_hit = run(*args, backend="python")
    assert result["auto_export_status"] == "ok" and cached["auto_export_status"] == "cache_hit"
    assert result["headlines"] == cached["headlines"]
    assert result["ledger"]["row_digest"] == cached["ledger"]["row_digest"]
    assert result["export"]["meta"]["lean"]["version"] == "4.36.0"
    assert result["export"]["meta"]["format"]["version"] == "3.1.0"
    assert all(x["kernel"]["status"] == "present" for x in result["headlines"].values())
    assert all(row["outcome"] == "REVIEW" for row in result["ledger"]["rows"])
    warnings = {n for f in result["findings"] if f["severity"] == "warning" for n in f["roots"]}
    if case == "adversarial":
        assert warnings == {"forwarded", "named", "unreachableLocal"}
        root = result["headlines"]["forwarded"]
        assert "SmuggledClass.upper" in root["kernel"]["value_refs"]
        recorded, _ = run("scan", dest, "--root", "forwarded", "--export", FIX / "forwarded.ndjson")
        for field in ("proof_digest", "type_digest", "export_proof_closure_digest"):
            original = next(r for r in result["ledger"]["rows"] if r["root_name"] == "forwarded")
            assert recorded["ledger"]["rows"][0][field] == original[field]
    elif case == "clean":
        assert not warnings
    else:
        assert warnings == {"checked"}
        assert (dest / "Main.lean").read_bytes() == (base / "clean/Main.lean").read_bytes()
        delta, _ = run("diff", base / "clean", dest, "--json")
        (change,) = delta["changes"]
        assert change["change"] == "instance_changed" and change["proof_closure_changed"]
        assert not change["type_changed"] and not change["root_proof_changed"]
    return dict(
        case=case,
        backend=result["auto_export"]["backend"],
        build_scan_s=elapsed,
        python_cache_hit_s=elapsed_hit,
        modules=result["auto_export"]["modules"],
        roots=sorted(result["headlines"]),
        warning_roots=sorted(warnings),
    )


def main():
    if not __debug__:
        raise SystemExit("verification requires assertions")
    with tempfile.TemporaryDirectory(prefix="speccone-lean-") as tmp:
        base = Path(tmp)
        (base / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n")
        prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=base, text=True).strip()
        exporter = Path(prefix) / "bin/leanexport"
        cases = ["adversarial", "clean"] + [
            p.stem for p in sorted((FIX / "variants").glob("*.lean"))
        ]
        print(json.dumps([check(base, c, exporter) for c in cases], indent=2))


if __name__ == "__main__":
    main()
