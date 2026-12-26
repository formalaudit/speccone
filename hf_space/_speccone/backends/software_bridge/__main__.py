"""CI entry point. A successful command never authorizes a release."""

import argparse
import json
import sys
from pathlib import Path

from . import scan, to_html, to_sarif


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument(
        "--baseline", type=Path, help="Compare against a source tree with matching paths"
    )
    p.add_argument("--format", choices=("ledger", "sarif", "html"), default="ledger")
    p.add_argument(
        "--fail-on",
        choices=("never", "trust", "warning"),
        default="never",
        help="Exit 1 for hard trust sites or for any review site",
    )
    args = p.parse_args(argv)
    try:
        ledger = scan(args.source, baseline=args.baseline)
    except (OSError, ValueError) as exc:
        print(f"Inspection failed. {exc}", file=sys.stderr)
        return 2
    if args.format == "html":
        print(to_html(ledger))
    else:
        doc = to_sarif(ledger) if args.format == "sarif" else ledger
        print(json.dumps(doc, ensure_ascii=False, indent=2))
    if ledger["diagnostics"]:
        return 2
    return int(
        any(
            args.fail_on == "warning" or args.fail_on == "trust" and f["trust_block"]
            for f in ledger["findings"]
        )
    )


if __name__ == "__main__":
    raise SystemExit(main())
