"""Review the whole working tree without importing code from the subject.

Run with python -I -B -m speccone.review_hook in the installed environment.
Findings are advisory. A failed scan or unreadable report returns 2.
"""

import json
import subprocess
import sys

_LIMIT = 6


def _summary(report):
    runs = report["runs"]
    if not runs:
        raise ValueError("missing SARIF run")
    rows = [row for run in runs for row in run["results"]]
    lines = [f"SpecCone: {len(rows)} source signals. Review only."]
    for row in rows[:_LIMIT]:
        loc = row["locations"][0]["physicalLocation"]
        where = loc["artifactLocation"]["uri"] + ":" + str(loc["region"]["startLine"])
        # Escape control characters from filenames before writing to the terminal.
        lines.append(json.dumps([row["ruleId"], where, row["level"]], ensure_ascii=True))
    if len(rows) > _LIMIT:
        lines.append("Inspect all locations with speccone scan . --format sarif")
    if any(
        run.get("properties", {}).get("diagnostics")
        or any(inv.get("toolExecutionNotifications") for inv in run.get("invocations", []))
        for run in runs
    ):
        lines.append(
            "Scan diagnostics present. Check coverage with speccone scan . --format ledger"
        )
    return "\n".join(lines)


def main():
    command = [
        sys.executable,
        "-I",
        "-B",
        "-m",
        "speccone",
        "scan",
        ".",
        "--backend",
        "auto",
        "--format",
        "sarif",
    ]
    try:
        proc = subprocess.run(command, capture_output=True, check=True)
        message = _summary(json.loads(proc.stdout))
    except (OSError, subprocess.CalledProcessError, ValueError, KeyError, IndexError, TypeError):
        print(
            "SpecCone could not scan this project. Run the scan locally for details.",
            file=sys.stderr,
        )
        return 2
    print(message)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
