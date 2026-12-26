#!/usr/bin/env python3
"""Render a pinned caller, or stage a separate push-only SARIF workflow on stdout.

Without arguments, inspect the bundled workflow without assuming a Git revision.
With a checkout and pin, read only local Git objects. Identity, permissions and
hosted execution must be reviewed separately. No working tree edits or uploads.
"""

import argparse
import os
import re
import subprocess
from pathlib import Path

WORKFLOW = ".github/workflows/speccone-audit.yml"
SECURITY = ".github/workflows/speccone-security.yml"
REPOSITORY = "formalaudit/speccone"


def require_pin(sha):
    if not re.fullmatch(r"[0-9a-f]{40}", sha) or len(set(sha)) == 1:
        raise ValueError("Provide the full reviewed commit, lowercase hexadecimal")


def at_commit(checkout, commit, path):
    require_pin(commit)
    env = dict(
        os.environ,
        GIT_NO_LAZY_FETCH="1",
        GIT_ALLOW_PROTOCOL="",
        GIT_TERMINAL_PROMPT="0",
        GIT_OPTIONAL_LOCKS="0",
    )

    def git(*args):
        command = ["git", "--no-replace-objects", "-C", str(checkout)] + list(args)
        return subprocess.check_output(command, env=env, text=True, stderr=subprocess.PIPE)

    if git("cat-file", "-t", commit).strip() != "commit":
        raise ValueError("Pin is not a commit object")
    return git("cat-file", "blob", commit + ":" + path)


def pinned_actions(source):
    refs = re.findall(r"^\s*(?:- )?uses:\s*(\S+)", source, re.MULTILINE)
    if not refs:
        raise ValueError("No action pins")
    for ref in refs:
        require_pin(ref.partition("@")[2])
    return refs


def caller(commit, security=False):
    require_pin(commit)
    # Separate files avoid granting code-scanning permissions to a PR.
    workflow = SECURITY if security else WORKFLOW
    event = "{push: {branches: [main]}}" if security else "[pull_request]"
    permissions = "contents: read"
    if security:
        permissions += ", actions: read, security-events: write"
    return "\n".join(
        (
            "name: SpecCone" + (" security" if security else " review"),
            f'"on": {event}',
            "permissions: {" + permissions + "}",
            "jobs:",
            "  audit: {uses: " + REPOSITORY + "/" + workflow + "@" + commit + "}",
        )
    )


def security_template(base, codeql_commit):
    """Derive a candidate from the audited read-only workflow for later review."""
    require_pin(codeql_commit)
    pinned_actions(base)
    anchor = "permissions:\n  contents: read\njobs:\n  scan:\n"
    if (
        base.count(anchor) != 1
        or "workflow_call:" not in base
        or "GITHUB_STEP_SUMMARY" not in base
        or "path: speccone.sarif" not in base
        or "upload-sarif" in base
    ):
        raise ValueError("Unexpected workflow layout. Inspect the checkout.")
    extended = base.replace(
        anchor,
        """permissions:
  contents: read
  actions: read
  security-events: write
jobs:
  scan:
    if: github.event_name == 'push' && github.ref == 'refs/heads/main'
""",
    )
    return (
        extended.rstrip()
        + """
      - name: Publish the reviewed branch scan
        uses: github/codeql-action/upload-sarif@"""
        + codeql_commit
        + """
        with:
          sarif_file: speccone.sarif
          checkout_path: subject
          category: speccone-source"""
    )


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("checkout", type=Path, nargs="?")
    p.add_argument("reviewed_commit", nargs="?")
    p.add_argument(
        "--security",
        action="store_true",
        help="Emit the second caller only after the candidate workflow has its own reviewed pin",
    )
    p.add_argument(
        "--stage-security",
        nargs=2,
        metavar=("CODEQL_CHECKOUT", "CODEQL_COMMIT"),
        help="Print the candidate reusable workflow, never an upload command",
    )
    args = p.parse_args()
    if args.security and args.stage_security:
        p.error("Select a single output")
    preview = args.checkout is None and args.reviewed_commit is None
    if not (args.checkout and args.reviewed_commit) and (
        not preview or args.security or args.stage_security
    ):
        p.error("Supply both a local checkout and a reviewed commit")
    try:
        if preview:
            source = (Path(__file__).resolve().parents[1] / WORKFLOW).read_text(encoding="utf-8")
        else:
            source = at_commit(
                args.checkout, args.reviewed_commit, SECURITY if args.security else WORKFLOW
            )
        refs = pinned_actions(source)
        if args.stage_security:
            tree, pin = args.stage_security
            if "sarif_file:" not in at_commit(tree, pin, "upload-sarif/action.yml"):
                raise ValueError("Missing SARIF upload action")
            print(security_template(source, pin))
        else:
            if not all(
                word in source
                for word in ("workflow_call:", "GITHUB_STEP_SUMMARY", "speccone.sarif")
            ):
                raise ValueError("Missing workflow interface")
            if args.security:
                if (
                    "github.event_name == 'push' && github.ref == 'refs/heads/main'" not in source
                    or not any(ref.startswith("github/codeql-action/upload-sarif@") for ref in refs)
                ):
                    raise ValueError("Missing protected push filter or upload step")
            elif "security-events: write" in source or "upload-sarif" in source:
                raise ValueError("PR workflow must remain read-only")
            if preview:
                print(f"Local preview of {WORKFLOW} ({len(refs)} pinned steps)")
                for ref in refs:
                    print(f"  {ref}")
                print("To render a caller, supply a local checkout and a reviewed commit.")
            else:
                print(caller(args.reviewed_commit, args.security))
    except (subprocess.CalledProcessError, ValueError, OSError) as exc:
        p.error(
            str(exc)
            if isinstance(exc, ValueError)
            else "Required local Git objects are unavailable"
        )


if __name__ == "__main__":
    main()
