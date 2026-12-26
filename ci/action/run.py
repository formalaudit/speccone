"""Read-only checkout adapter. Imports come exclusively from the pinned action tree."""

import json
import os
import sys
import tarfile
import tempfile
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from speccone.checks import scan  # noqa: E402
from speccone.parser import excluded_path  # noqa: E402
from speccone.sarif import sarif  # noqa: E402


def child(root, path):
    candidate = root / path
    if (
        Path(path).is_absolute()
        or excluded_path(candidate)
        or not candidate.resolve().is_relative_to(root)
    ):
        raise ValueError("invalid checkout input")
    return candidate.resolve(strict=True)


def main():
    workspace = Path(os.environ["GITHUB_WORKSPACE"]).resolve(strict=True)

    def inspect(path):
        root = child(workspace, path)
        tex = os.environ.get("SC_TEX")
        return sarif(scan(root, findings_only=True, tex=child(root, tex) if tex else None))

    enabled = os.environ.get("SC_SARIF", "true")
    if enabled not in ("true", "false"):
        raise ValueError("invalid output switch")
    data = inspect(os.environ.get("SC_PATH", "."))
    run = data["runs"][0]
    if baseline := os.environ.get("SC_BASELINE"):

        def key(x):
            return x["partialFingerprints"]["speccone/v1"], x["level"]

        remaining = Counter(key(r) for r in inspect(baseline)["runs"][0]["results"])
        results = []
        for r in run["results"]:
            if remaining[key(r)]:
                remaining[key(r)] -= 1
            else:
                results.append(r)
        run["results"] = results
    counts = Counter(x["level"] for x in run["results"])
    if enabled == "true":
        with tempfile.NamedTemporaryFile(
            dir=os.environ["RUNNER_TEMP"], suffix=".sarif", mode="w", delete=False
        ) as f:
            json.dump(data, f)
        with open(os.environ["GITHUB_OUTPUT"], "a") as out:
            print("sarif=" + f.name, file=out)
    with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as out:
        print("## SpecCone source review" + (" · new findings" if baseline else ""), file=out)
        for level in ("error", "warning", "note"):
            print(f"- {level} · {counts[level]}", file=out)
    return int(bool(counts["error"]))


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, KeyError, OSError, EOFError, tarfile.TarError):
        sys.exit(2)
