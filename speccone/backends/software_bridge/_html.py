"""Offline HTML view. Interpolate only escaped text from the audited sources."""

from collections import defaultdict
from html import escape as esc

from .unified_ledger import TITLES, _signal_rows

_HEAD = """<!doctype html><html lang="en"><head><meta charset="utf-8">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'unsafe-inline'; base-uri 'none'">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>Proof / Verification Nutrition Label</title>
<style>
*{box-sizing:border-box}body{margin:0;background:#f6f4ee;color:#162f38;font:16px/1.5 system-ui,sans-serif}
main{max-width:1080px;padding:36px 5vw 64px;margin:auto}h1{font:600 clamp(26px,4vw,42px)/1.15 Georgia,serif;margin:12px 0}
h2{font-size:21px;margin:32px 0 10px}header{border-top:5px solid #193b42;padding-top:16px}
small,.muted{color:#48646c}small{letter-spacing:.09em;font-weight:700}
.stats{display:grid;grid-template-columns:repeat(auto-fit,minmax(125px,1fr));gap:12px;margin:24px 0}
.stats div{background:#dbeae4;padding:14px 18px;border-radius:10px}b{display:block;font-size:28px}
article,details{background:white;border-radius:8px;margin:9px 0;padding:14px 18px;overflow-wrap:anywhere}
article{border-left:4px solid #cc8630}article.block{border-color:#a83e32}strong{color:#914420}
summary{cursor:pointer}code,pre{font:14px/1.55 ui-monospace,monospace;white-space:pre-wrap;overflow-wrap:anywhere}
pre{margin:8px 0;background:#f2f5f5;padding:10px;border-radius:6px}p{margin:8px 0}
a{color:#146358}footer{margin:32px 0;font-size:13px;overflow-wrap:anywhere}li{margin-bottom:6px}
:target{scroll-margin-top:16px;background-color:#ffefd6}
</style></head><body><main><header><small>SPECCONE &nbsp; / &nbsp; SOURCE REVIEW</small>
<h1>Proof / Verification Nutrition Label</h1>
<p>Source inspection only. No native proof checks. Release disabled.</p></header>"""


def _loc(a):
    return f"{esc(a['file'])} · {a['line']}:{a['column']}"


def render(ledger):
    summary = ledger["summary"]
    out = [_HEAD, '<section class="stats">']
    for title, n in [
        ("Files", summary["files"]),
        ("Declarations", summary["declarations"]),
        ("Findings", summary["findings"]),
        ("Blocked rows", summary["by_outcome"].get("TRUST_BLOCK", 0)),
        ("Diagnostics", summary["diagnostics"]),
    ]:
        out.append(f"<div><b>{n}</b>{title}</div>")
    out.append('</section><p class="muted">')
    out.append(
        " &nbsp; · &nbsp; ".join(
            f"{esc(k.title())} {n}" for k, n in sorted(summary["by_language"].items())
        )
    )
    out.append(' &nbsp; / &nbsp; <a href="#files">Browse source contracts</a></p>')
    if ledger["diagnostics"]:
        out.append("<h2>Coverage gaps</h2>")
        for d in ledger["diagnostics"]:
            out.append(f"<p>{esc(d['file'])} · {d['line']} — {esc(d['message'])}</p>")
    out.append("<h2>Review locations</h2>")
    if not ledger["findings"]:
        out.append("<p>No rules fired. The specification and proof still require review.</p>")
    owners = _signal_rows(ledger)
    for f in sorted(ledger["findings"], key=lambda f: f["severity"]):
        oid = esc(owners[f["file"], f["declaration_byte"]]["obligation_id"])
        style = "block" if f["trust_block"] else "review"
        title = TITLES[f["rule"].split("-")[-1]]
        out.append(
            f'<article class="{style}"><strong>{esc(f["rule"])} · {title}</strong>'
            f" &nbsp; {style.upper()}<p><code>{_loc(f)} · {esc(f['declaration'])}</code></p>"
            f"<p>{esc(f['message'])}</p><pre>{esc(f['quote'])}</pre>"
        )
        e = f["evidence"]
        if e.get("missing"):
            out.append("<p>Look for " + esc(", ".join(e["missing"])) + ".</p>")
        if e.get("cause"):
            out.append("<p>" + esc(e["cause"]) + "</p>")
        for change in e.get("changes", []):
            c = change["source"]
            origin = "Baseline" if change["change"] == "removed" else "Current"
            out.append(
                f"<p>{origin} · {esc(change['change'])} {esc(c['kind'])} · {_loc(c)}</p>"
                f"<pre>{esc(c['quote'])}</pre>"
            )
        for rel in f["related"]:
            out.append(f"<p>Related · {_loc(rel)}</p><pre>{esc(rel['quote'])}</pre>")
        out.append(f'<a href="#row-{oid}">View contract</a></article>')
    out.append(
        '<h2 id="files">Source contracts</h2><p>Rows without findings remain unreviewed.</p>'
    )
    index = defaultdict(list)
    for r in ledger["rows"]:
        index[r["artifact_anchor"]["file"]].append(r)
    for f in ledger["files"]:
        name = f["file"]
        count = f["findings"]
        label = "finding" if count == 1 else "findings"
        out.append(f"<details><summary>{esc(name)} · {count} {label}</summary>")
        for r in index[name]:
            out.append(
                f'<p id="row-{esc(r["obligation_id"])}">{r["artifact_anchor"]["line"]} · '
                f"{esc(r['outcome'])} · {esc(r['root_name'])}</p>"
                f"<pre>{esc(r['quote'])}</pre>"
            )
            for c in r["clauses"]:
                if c["kind"] == "invariant":
                    out.append(f"<p>Loop invariant · {c['line']}</p><pre>{esc(c['quote'])}</pre>")
        out.append("</details>")
    out.append(
        f"<footer>{esc(ledger['schema'])} · snapshot {esc(ledger['snapshot_id'])}</footer></main></body></html>"
    )
    return "\n".join(out)
