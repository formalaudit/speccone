"""No CLI or toolchain involved. All verdicts come from the static SpecCone API."""

from __future__ import annotations

import json
import re
import tempfile
from functools import lru_cache
from importlib import import_module
from pathlib import Path

if __package__:
    from . import safe_fetch as safe
    from . import ui_renderer as ui
else:
    import safe_fetch as safe
    import ui_renderer as ui

# In the CLI use the installed engine. The Space carries a source-only copy of
# that same engine so that uploading hf_space alone also works without PyPI.
_BASE = (
    "speccone"
    if __package__ == "speccone.web"
    else (f"{__package__}._speccone" if __package__ else "_speccone")
)
checks = import_module(_BASE + ".checks")
parser = import_module(_BASE + ".parser")
diff = import_module(_BASE + ".diff")
demo = import_module(_BASE + ".demo")
sarif = import_module(_BASE + ".sarif").sarif

MAX_SNIPPET = 64_000
MAX_TEX = 96_000
MAX_SIGNATURE = 4096
MAX_RESULT = 8_000_000


def _text(text, limit):
    if not isinstance(text, str) or "\0" in text:
        raise safe.WebError("Expected plain UTF-8 text.")
    if len(text.encode()) > limit:
        raise safe.WebError(f"Text exceeds the {limit:,}-byte limit.", 413)
    return text


def _mapping(path):
    file = path / "speccone.json"
    if not file.is_file():
        return None
    # No paths outside this private copy, even for a project-supplied mapping.
    if file.stat().st_size > 128_000:
        raise safe.WebError("Scope mapping is too large.", 413)
    mappings = json.loads(file.read_bytes())
    if not isinstance(mappings, list) or len(mappings) > 256:
        raise safe.WebError("Expected up to 256 scope mappings in speccone.json.")
    count = 0
    for m in mappings:
        if not isinstance(m, dict) or not isinstance(m.get("file"), str):
            raise safe.WebError("Invalid document mapping in speccone.json.")
        document = safe._path(m["file"])
        if document.suffix not in {".md", ".tex", ".txt"} or not (path / document).is_file():
            raise safe.WebError("The mapped document is unavailable.")
        count += max(1, len(m.get("roots", [])))
    if count > 512:
        raise safe.WebError("Too many mapped roots.", 413)
    return file


def _read(path, tex_text=None):
    try:
        mapping = _mapping(path)
        with tempfile.TemporaryDirectory(prefix="sc-paper-") as paper:
            tex = path / "paper/main.tex"
            if tex_text:
                tex = Path(paper, "Companion.tex")
                tex.write_text(_text(tex_text, MAX_TEX), encoding="utf-8")
            if tex.is_file() and tex.stat().st_size > MAX_TEX:
                raise safe.WebError("Companion TeX exceeds 96,000 bytes.", 413)
            report = checks.scan(path, tex=tex if tex.is_file() else None, mapping=mapping)
        if len(report["ledger"]["rows"]) > 1024:
            raise safe.WebError(
                "Too many obligations for the web view. Scan a smaller project.", 413
            )
        return report
    except safe.WebError:
        raise
    except (UnicodeError, ValueError, TypeError, KeyError, OSError, RecursionError, IndexError):
        raise safe.WebError(
            "Could not read the project. Check Lean, TeX and scope mappings.", 422
        ) from None


def _summary(report):
    rows = report["ledger"]["rows"]
    inputs = sorted({a["name"] for r in rows for a in r["assumption_tree"]})
    blocked = any(r["outcome"] == "TRUST_BLOCK" for r in rows)
    forwarded = any(
        r["declared_scope"] == "full"
        and any(a["uses"] and a["producer_status"] == "unlocated" for a in r["assumption_tree"])
        for r in rows
    )
    return {
        "files": report["files"],
        "declarations": report["declarations"],
        "roots": len(report["headlines"]),
        "findings": len(report["findings"]),
        "inputs": inputs,
        "paper": report["evidence"]["paper"],
        "status": "TRUST_BLOCK" if blocked else "P0_SIGNAL" if forwarded else "REVIEW",
        "diagnostics": report["diagnostics"],
        "ambiguous": len(report["ambiguous_refs"]),
    }


def _markdown(report, summary, signature=None):
    # Untrusted text is confined to indented code blocks, including every newline.
    def code(text):
        return "\n".join("    " + line for line in str(text).splitlines())

    out = [
        "# SpecCone · Assumption Ledger",
        "",
        ui.BANNER,
        "",
        f"**{summary['status']}** · {summary['roots']} roots · {summary['findings']} findings",
        "",
    ]
    if signature:
        out += ["## Signature comparison", "", code(json.dumps(signature, ensure_ascii=False)), ""]
    for row in report["ledger"]["rows"]:
        anchor = row.get("artifact_anchor") or {}
        items = [
            row["root_name"] or "(unmapped claim)",
            f"Source: {anchor.get('file', '—')}:{anchor.get('line', '—')}",
            f"Scope: {row['declared_scope']} · {row['outcome']}",
            f"Claim: {row['quote']}",
        ]
        for a in row["assumption_tree"]:
            items.append(f"Input: {a['name']} · {a['producer_status']}")
        out += [code("\n".join(items)), ""]
    out += ["## Static signals and limits", ""]
    for f in report["findings"]:
        out += [code(f"{f['rule']} {f['file']}:{f['line']} · {f['message']}"), ""]
    out += [code(d) for d in report["diagnostics"]]
    return "\n".join(out) + "\n"


def _result(report, signature=None):
    summary = _summary(report)
    if signature and signature["status"] == "mismatch" and summary["status"] != "TRUST_BLOCK":
        summary["status"] = "P0_SIGNAL"
    result = {
        "summary": summary,
        "ledger": report["ledger"],
        "findings": report["findings"],
        "sarif": sarif(report),
        "markdown": _markdown(report, summary, signature),
        "signature": signature,
    }
    result["html"] = ui.audit_card(result)
    return result


def scan_uploaded_or_fetched_dir(path, tex_text=None):
    """Read a local directory as data. Web clients may not submit server paths."""
    with safe.source_copy(path) as tree:
        return _result(_read(tree, tex_text))


def _cones(path, report):
    project = parser.parse_repo(path)
    output = {}
    for name in report["headlines"]:
        semantic = project.cone(name, semantic=True)
        proof = project.cone(name) - semantic
        output[name] = {
            "statement": sorted(semantic - {name})[:128],
            "proof": sorted(proof)[:128],
            "truncated": len(semantic) > 129 or len(proof) > 128,
        }
    return output


def _comparison(before, after):
    a, b = _read(before), _read(after)
    delta = diff.compare(a["ledger"], b["ledger"])
    sides = [
        {
            "summary": _summary(r),
            "cones": _cones(p, r),
            "rows": [
                {
                    "root": row["root_name"],
                    "scope": row["declared_scope"],
                    "signature": row["binder_tree"]["signature"],
                    "outcome": row["outcome"],
                    "inputs": [i["name"] for i in row["assumption_tree"]],
                }
                for row in r["ledger"]["rows"]
            ],
        }
        for p, r in [(before, a), (after, b)]
    ]
    result = {"diff": delta, "before": sides[0], "after": sides[1]}
    result["html"] = ui.diff_card(result)
    return result


def diff_two_dirs(v1_dir, v2_dir):
    with safe.source_copy(v1_dir) as before, safe.source_copy(v2_dir) as after:
        return _comparison(before, after)


def _signature(lean_code, expected):
    # Conservative text comparison. Compare *all* binders. Never erase a
    # precondition just because the text after the last colon is unchanged.
    decls = [d for d in parser.parse_source(lean_code).declarations if d.theorem and not d.private]
    if len(decls) != 1:
        return {
            "status": "unresolved",
            "expected": expected,
            "observed": "Expected one public theorem.",
        }
    decl = decls[0]
    # A let or have inside the result type has its own top-level :=.
    cut, _ = parser._split(parser.mask(decl.source), decl.kind)
    if decl.source[cut : cut + 2] != ":=":
        return {
            "status": "unresolved",
            "expected": expected,
            "observed": "Missing proof delimiter.",
        }
    header = decl.source[:cut].strip()
    # Keep literal contents and binder names. Support a declaration, a binder
    # list, or a bare goal on a theorem that has no argument list.
    clean = re.sub(r"^\s*(?:theorem|lemma)\s+", "", header)
    short = parser.IDENT.match(clean)
    tail = clean[short.end() :].strip() if short else clean
    candidates = [header, clean, tail]
    if tail.startswith(":"):
        candidates.append(tail[1:].strip())

    def tokens(text):
        return re.findall(r'"(?:\\.|[^"\\])*"|«[^»]*»|[\w\']+|:=|->|=>|\S', text)

    same = any(tokens(expected) == tokens(c) for c in candidates)
    if decl.context or not decl.type:
        return {"status": "unresolved", "expected": expected, "observed": header}
    return {"status": "match" if same else "mismatch", "expected": expected, "observed": header}


def check_single_snippet(lean_code, expected_signature=None):
    code = _text(lean_code, MAX_SNIPPET)
    if not code.strip():
        raise safe.WebError("Paste a Lean theorem or lemma to review.")
    expected = _text(expected_signature or "", MAX_SIGNATURE).strip()
    with tempfile.TemporaryDirectory(prefix="sc-snippet-") as folder:
        path = Path(folder)
        (path / "Main.lean").write_text(code, encoding="utf-8")
        report = _read(path)
        return _result(report, _signature(code, expected) if expected else None)


@lru_cache(maxsize=1)
def _showcase():
    source = demo.demo()  # Checks the packaged SHA-256 pins before scanning.
    lessons = ["OPEN INPUT", "REPAIR CANDIDATE", "DISCLOSED INPUT", "UNLINKED"]
    versions = [
        {"id": name, "label": label, "ledger": ledger}
        for (name, ledger), label in zip(source["snapshots"].items(), lessons)
    ]
    result = {
        "versions": versions,
        "repair": source["repair"],
        "disclosure": source["disclosure"],
        "trap": source["trap"],
    }
    result["html"] = ui.showcase(result)
    return json.dumps(result, ensure_ascii=False)


def run_builtin_showcase():
    """Return a fresh JSON-compatible object. Only the immutable demo is memoized."""
    return json.loads(_showcase())
