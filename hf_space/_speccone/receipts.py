"""Parse externally captured verification reports. These observations grant no trust."""

from __future__ import annotations

import re

from .export_ir import TRUSTED

SAFEVERIFY = "b291b588a53999a7e837dda61c7dbfe8c550c814"
SCHEMA = "speccone.check/1"
KINDS = {
    "definition",
    "theorem",
    "axiom",
    "opaque",
    "quotient",
    "inductive",
    "constructor",
    "recursor",
}


class Violation(ValueError):
    pass


def names(value, *, nonempty=False):
    if (
        not isinstance(value, list)
        or any(not isinstance(s, str) or not s.strip() for s in value)
        or len(value) != len(set(value))
        or nonempty
        and not value
    ):
        raise ValueError("expected a unique name array")
    return set(value)


def axiom_report(refute_name, report):
    """Accept one complete Lean print-axioms record, including explicit axiom freedom."""
    if not isinstance(report, str) or not isinstance(refute_name, str) or not refute_name.strip():
        raise ValueError("missing axiom report or refutation name")
    match = re.fullmatch(
        r"'"
        + re.escape(refute_name)
        + r"'\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^\[\]]+)\])",
        report.strip(),
    )
    if not match:
        raise ValueError("missing, ambiguous or misbound axiom report")
    return names([x.strip() for x in match[1].split(",")]) if match[1] else set()


def _axioms(value):
    if names(value) - TRUSTED:
        raise Violation("unapproved axioms")


def _safe(raw, expected, version):
    if version != SAFEVERIFY or not isinstance(raw, list) or not raw:
        raise ValueError("unsupported SafeVerify build or missing outcome pairs")
    seen = set()
    for pair in raw:
        if not isinstance(pair, list) or len(pair) != 2:
            raise ValueError("expected [name, SafeVerifyOutcome]")
        n, row = pair
        if not isinstance(n, str) or not n.strip() or n in seen:
            raise ValueError("missing or duplicate declaration")
        seen.add(n)
        if not isinstance(row, dict) or set(row) != {"failureMode", "targetInfo", "solutionInfo"}:
            raise ValueError("unknown SafeVerify outcome")
        if row["failureMode"] is not None:
            raise Violation(f"failureMode for {n}: {row['failureMode']}")
        kinds = []
        for key in ("targetInfo", "solutionInfo"):
            item = row[key]
            if not isinstance(item, dict) or set(item) != {"constInfo", "axioms"}:
                raise ValueError("declaration absent from current module")
            kind = item["constInfo"]["kind"]
            if kind not in KINDS:
                raise ValueError("unknown declaration kind")
            kinds.append(kind)
            names(item["axioms"])  # target stubs may have sorryAx
        if kinds[0] != kinds[1]:
            raise Violation("kind mismatch")
        _axioms(row["solutionInfo"]["axioms"])
    if not expected <= seen:
        raise ValueError("missing target outcome")
    return "current_module"


def _palomar(raw, expected, version, commit):
    if (
        type(raw["schema_version"]) is not int
        or raw["schema_version"] not in (1, 2)
        or version != str(raw["schema_version"])
    ):
        raise ValueError("unknown mechanical report")
    if raw["status"] == "fail":
        raise Violation("mechanical failure")
    if raw["status"] != "pass" or raw["stage"] != "complete" or raw["errors"] != []:
        raise ValueError("incomplete verification")
    if not commit or not re.fullmatch("[a-f0-9]{40}", commit) or raw["source"]["commit"] != commit:
        raise ValueError("mismatched commit")
    cfg = raw["comparator"]
    if not expected <= names(cfg["theorem_names"], nonempty=True):
        raise ValueError("uncompared target")
    _axioms(cfg["permitted_axioms"])
    kernels = raw["kernels"]
    if not isinstance(kernels, list) or not kernels:
        raise ValueError("missing independent kernel")
    accepted = names([k["name"] for k in kernels])
    attempts = raw["kernel_attempts"]
    if not isinstance(attempts, list) or not attempts:
        raise ValueError("missing kernel attempts")
    if any(a["status"] == "rejected" for a in attempts):
        raise Violation("kernel rejection")
    if not any(
        a["name"] in accepted and a["name"] == "con-ron" and a["status"] == "accepted"
        for a in attempts
    ):
        raise ValueError("missing second-kernel acceptance")
    return "compared_declarations"


def nano_count(summary):
    result = re.fullmatch(
        r"Checked ([1-9]\d*) declarations with no (?:typechecker )?errors", summary.strip()
    )
    if not result:
        raise ValueError("unrecognized NanoDa output")
    return int(result[1])


def _nanoda(raw, expected, version, export):
    if version == "4k/1":
        if (
            not export
            or not re.fullmatch("[0-9a-f]{64}", export["stream_sha256"])
            or raw["export"]["sha256"] != export["stream_sha256"]
        ):
            raise ValueError("export binding mismatch")
        if "replay_exit_codes" in raw:
            code = raw["replay_exit_codes"]["nanoda_bin"]
            if type(code) is not int or code != 0:
                raise Violation("failed archived NanoDa exit")
        if not expected <= names(raw["export"]["targets"], nonempty=True):
            raise ValueError("target absent from export")
        raw = dict(raw, declarations=export["declarations"], export_axioms=raw["export"]["axioms"])
        version = "checked-count/1"
    if version != "checked-count/1" or not isinstance(raw, dict):
        raise ValueError("unsupported NanoDa capture")
    if type(raw["declarations"]) is not int or nano_count(raw["nanoda_bin"]) != raw["declarations"]:
        raise ValueError("missing NanoDa success or count mismatch")
    if not expected <= names(raw["targets"], nonempty=True):
        raise ValueError("target not exported")
    if not isinstance(raw["axioms"], dict) or set(raw["axioms"]) != set(raw["targets"]):
        raise ValueError("incomplete target axiom coverage")
    for ax in raw["axioms"].values():
        _axioms(ax)
    _axioms(raw["export_axioms"])
    return "export_only"


def ingest_receipt(envelope, *, snapshot_id, targets, commit=None, export=None):
    """The caller, not the capture, chooses the expected snapshot and target set."""

    def result(status, reason, scope=None):
        return dict(status=status, reason=reason, scope=scope, artifact_trust="NOT_CHECKED")

    try:
        expected = names(targets, nonempty=True)
        if (
            envelope["schema"] != SCHEMA
            or not re.fullmatch("[0-9a-f]{64}", snapshot_id)
            or envelope["snapshot_id"] != snapshot_id
        ):
            raise ValueError("unsupported capture or stale snapshot")
        tool, version, raw = envelope["tool"], envelope["version"], envelope["report"]
        if type(envelope["exit_code"]) is not int or envelope.get("timed_out", False) is not False:
            raise ValueError("missing exit status or timed out")
        if envelope["global_axiom_violations"] != []:
            raise Violation("global axiom violation")
        if envelope["exit_code"] != 0:
            raise Violation("nonzero exit")
        if envelope.get("import_only", False) is not False:
            raise ValueError("import-only evidence")
        if tool == "SafeVerify":
            scope = _safe(raw, expected, version)
        elif tool == "Palomar":
            scope = _palomar(raw, expected, version, commit)
        elif tool == "nanoda_bin":
            scope = _nanoda(raw, expected, version, export)
        else:
            raise ValueError("unsupported checker")
        return result("observed_pass", "external report, provenance unauthenticated", scope)
    except Violation as exc:
        return result("rejected", str(exc))
    except (ValueError, TypeError, KeyError, AttributeError) as exc:
        return result("not_checked", str(exc))
