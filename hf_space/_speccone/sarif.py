"""SARIF 2.1.0 rendering for GitHub Code Scanning."""

from __future__ import annotations

import hashlib
import os
import re
from urllib.parse import quote, urlsplit

from . import __version__
from .checks import RULES


def _help_page(value: str | None) -> str | None:
    """Accept an operator-verified public rules page without making network requests."""
    if value is None:
        value = os.environ.get("SPECCONE_HELP_BASE_URL")
    if not value or re.search(r"[\s\\?#\x00-\x1f\x7f]", value):
        return None
    try:
        url = urlsplit(value)
        host = url.hostname or ""
        if url.scheme != "https" or url.username is not None or url.port == 0:
            return None
    except ValueError:
        return None
    if not re.fullmatch(r"(?:[a-z0-9](?:[a-z0-9-]{0,61}[a-z0-9])?\.)+[a-z]{2,63}", host):
        return None
    if host.endswith((".localhost", ".local", ".internal", ".invalid", ".lan", ".home.arpa")):
        return None
    return value


def sarif(report, *, help_base_url: str | None = None):
    """Render offline. An explicit rules page overrides the environment, even if empty."""
    help_page = _help_page(help_base_url)
    results = []
    rules = []
    for rule, text in RULES.items():
        descriptor = {"id": "SpecCone/" + rule, "shortDescription": {"text": text}}
        if help_page:
            descriptor["helpUri"] = f"{help_page}#{rule.lower()}"
        rules.append(descriptor)
    for finding in report["findings"]:
        path = quote(finding["file"], safe="/.-_")
        label = finding["declaration"]
        location = {"artifactLocation": {"uri": path}, "region": {"startLine": finding["line"]}}
        evidence = finding["evidence"]
        clause = (
            evidence.get("field")
            or evidence.get("id")
            or evidence.get("operation")
            or finding["message"]
        )
        instance = evidence.get("role") == "instance"
        if instance:
            clause = evidence["target"] + "/" + clause
        identity = "\n".join([finding["rule"], path, label, clause])
        results.append(
            {
                "ruleId": "SpecCone/" + finding["rule"],
                "level": finding["severity"],
                "message": {
                    "text": f"{label} — {finding['message'] if instance else RULES[finding['rule']]}"
                },
                "locations": [{"physicalLocation": location}],
                "partialFingerprints": {
                    "speccone/v1": hashlib.sha256(identity.encode()).hexdigest()
                },
                "properties": {
                    "roots": finding["roots"],
                    "origin": finding.get("origin", "source_guess"),
                    "declaration": label,
                    **({"instance": evidence} if instance else {}),
                    "clauseFingerprint": hashlib.sha256(clause.encode()).hexdigest(),
                },
            }
        )
    driver = {"name": "SpecCone", "semanticVersion": __version__, "rules": rules}
    run = {
        "tool": {"driver": driver},
        "results": results,
        "properties": {
            "riskScore": report["risk_score"],
            "mode": report["mode"],
            "diagnostics": report["diagnostics"],
        },
    }
    if "auto_export" in report:
        run["properties"]["auto_export"] = report["auto_export"]
    local = {
        root: info["local_instances"]
        for root, info in report["headlines"].items()
        if "local_instances" in info
    }
    if local:
        run["properties"]["local_instances"] = local
    return {
        "$schema": "https://json.schemastore.org/sarif-2.1.0.json",
        "version": "2.1.0",
        "runs": [run],
    }
