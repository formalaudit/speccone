"""Render one portable report with no network resources or untrusted active content."""

from __future__ import annotations

import argparse
import base64
import hashlib
from collections import Counter
from html import escape
from pathlib import Path

from speccone.neurosymbolic.protocol import TAXONOMY, decode

STYLE = """
:root{--ink:#102938;--muted:#516779;--rule:#dbe3e6;--teal:#016a56;--deep:#0e2737;--rust:#ae3142}
*{box-sizing:border-box}body{margin:0;background:#f3f6f6;color:var(--ink);font:15px/1.55 system-ui,sans-serif}
header{background:var(--deep);color:white;padding:24px 0 34px}main,header>div{margin:auto;width:min(1450px,94%)}
.brand,.line,.toolbar,.meta,nav{display:flex;align-items:center;gap:10px;flex-wrap:wrap}
.brand{font-weight:700;letter-spacing:-.04em;font-size:18px}.brand svg{width:26px;height:26px}
.brand span{margin-left:auto;font:12px ui-monospace,monospace;color:#bcdbde;letter-spacing:0}
h1{font-size:clamp(26px,3vw,41px);margin:20px 0 4px;letter-spacing:-.04em;line-height:1.12}
header p{color:#bfd1d9;margin:8px 0 0}h2,h3,p{margin:0 0 10px}h2{font-size:20px;letter-spacing:-.02em}
h3{font-size:14px;margin-top:18px}.label,small{color:var(--muted);font-size:12px}
.label{font:600 11px/1.4 ui-monospace,monospace;letter-spacing:.1em;text-transform:uppercase}
main{padding-bottom:38px}.stats{display:grid;grid-template-columns:repeat(4,1fr);gap:12px;margin:-14px 0 18px}
.stats div,.panel{border:1px solid var(--rule);background:white;border-radius:13px;box-shadow:0 2px 4px #18344304}
.stats div{padding:16px 21px}.stats b{font-size:30px;line-height:1.1;display:block;margin-top:6px;letter-spacing:-.04em}
.panel{padding:20px;min-width:0}.layout{display:grid;grid-template-columns:minmax(360px,.9fr) minmax(0,1.1fr);gap:16px;align-items:start}
button,input,select{color:inherit;font:inherit;border:1px solid var(--rule);background:white;border-radius:7px;padding:8px 11px;min-width:0}
button,summary,select{cursor:pointer}button:hover,summary:hover{color:var(--teal);background:#ebf6f2}
button:focus-visible,input:focus-visible,summary:focus-visible,select:focus-visible{outline:3px solid #2982c5;outline-offset:2px}
button[aria-pressed=true]{color:#086452;border-color:#269783;background:#e9f7f2}
.toolbar{margin:12px 0;font-size:13px}.toolbar input{flex:1;min-width:140px}
.taxa{display:grid;grid-template-columns:repeat(8,1fr);gap:5px;margin:12px 0}
.taxa button{font-size:11px;padding:8px 0 5px;display:grid;place-items:center;gap:3px}
.taxa b{font-size:13px}.meter{width:70%;height:4px;background:#eaf0f0;border-radius:4px;overflow:hidden}
.meter i{display:block;height:100%;background:#228875}
.scroll{max-height:620px;overflow:auto;margin:0 -6px;padding:0 6px}
table{border-collapse:collapse;width:100%;text-align:left;font-size:13px;table-layout:fixed}
th{font-size:11px;letter-spacing:.04em;color:var(--muted);position:sticky;top:0;background:white;padding:8px}
th:nth-child(2){width:86px}th:nth-child(3){width:94px}td{padding:11px 8px;border-top:1px solid var(--rule);overflow-wrap:anywhere}
td button{text-align:left;font:600 13px/1.4 ui-monospace,monospace;display:block;padding:0;background:none;border:0;overflow-wrap:anywhere;max-width:100%}
td small{display:block;margin-top:5px;font-size:11px}tr.selected{background:#eff8f6;box-shadow:inset 3px 0 #168570}
.chip,.tag{white-space:nowrap;display:inline-block;font-size:11px;padding:3px 8px;border-radius:5px;font-weight:650;letter-spacing:.01em}
.fail{color:var(--rust);background:#ffebee}.pass{color:var(--teal);background:#daf5e9}
.review{color:#8c4d03;background:#fff1d4}.quiet,.tag{color:#36556b;background:#ebf0f4}.tag{margin:2px 2px 0 0}
article{overflow-wrap:anywhere}article h2{font:650 19px/1.3 ui-monospace,monospace;margin:10px 0}
.meta{color:var(--muted);font-size:12px}.reason{font-size:15px;margin:14px 0}
nav{gap:6px;border-bottom:1px solid var(--rule);padding-bottom:12px;margin:16px 0 10px}
nav button{padding:6px 9px;font-size:13px}.line{justify-content:space-between}
details{margin-top:10px;border:1px solid var(--rule);border-radius:8px;overflow:hidden}
summary{padding:10px 12px;font-size:13px;font-weight:600}details>div{padding:0 12px 9px}
pre{font:12.6px/1.65 ui-monospace,SFMono-Regular,Consolas,monospace;white-space:pre-wrap;overflow-wrap:anywhere;background:#f3f6f8;
padding:12px;border-radius:8px;margin:8px 0;max-height:400px;overflow:auto;tab-size:2}
.diff{border-left:3px solid #2e8a76;background:#eff9f6}.code{background:#102938;color:#e2faf4;max-height:510px;font-size:13px}
.box{background:#f8fafb;border:1px solid var(--rule);padding:14px;margin-top:12px;border-radius:10px}
.box button{font-size:12px}.warn{color:#894605;font-weight:600}footer{border-top:1px solid var(--rule);margin-top:20px;padding:16px 0;color:var(--muted);font-size:12px}
[hidden]{display:none!important}.legend{margin:10px 0;color:var(--muted);font-size:12px}.sub{margin:10px 0;font-size:13px}
@media(max-width:940px){.layout{grid-template-columns:1fr}.scroll{max-height:350px}.stats{grid-template-columns:repeat(2,1fr)}}
@media(max-width:500px){.panel,.stats div{padding:12px}.taxa{grid-template-columns:repeat(4,1fr)}th:nth-child(2){width:57px}th:nth-child(3){width:77px}.brand span{margin:0}.stats b{font-size:23px}}
@media print{header{background:white;color:black}.layout{display:block}.scroll,pre{max-height:none}.toolbar,nav,.box button{display:none}article[hidden],article section[hidden]{display:block!important}.code{color:black;background:white}}
"""
SCRIPT = """
const all = (s, root=document) => [...root.querySelectorAll(s)], one = s => document.querySelector(s);
const rows = all('tbody tr'), cards = all('article'), q = one('#q'), state = one('#state');
let tag = '';
function select(id) {
  for (const row of rows) row.classList.toggle('selected', row.dataset.id===id);
  for (const card of cards) card.hidden=card.id!==id;
  one('#empty').hidden=!!id;
}
function filter() {
  let first='', n=0, active='';
  for (const row of rows) {
    row.hidden=!(row.textContent.toLowerCase().includes(q.value.trim().toLowerCase()) &&
        (!tag || row.dataset.tags.split(' ').includes(tag)) &&
        (!state.value || state.value===row.dataset.state));
    if (!row.hidden) {
      n++; first=first||row.dataset.id;
      if(row.classList.contains('selected')) active=row.dataset.id;
    }
  }
  one('#count').textContent=n+' of '+rows.length;
  select(active||first);
}
for (const b of all('.taxa button')) b.onclick=()=>{
  tag=tag===b.dataset.tag?'':b.dataset.tag;
  for(const x of all('.taxa button')) x.setAttribute('aria-pressed', x.dataset.tag===tag);
  one('#definition').textContent=tag?b.title:'Filter by taxonomy. Counts refer to theorems.';
  filter();
};
for (const r of rows) r.querySelector('button').onclick=()=>{
  select(r.dataset.id);
  if(innerWidth<=940) one('#inspector').scrollIntoView({block:'start'});
};
for (const card of cards) {
  for (const b of all('nav button',card)) b.onclick=()=>{
    for(const x of all('nav button',card)) x.setAttribute('aria-pressed',x===b);
    for(const s of all('section',card)) s.hidden=s.dataset.view!==b.dataset.view;
  };
  for (const b of all('.copy',card)) b.onclick=async()=>{
    const code=b.closest('.box').querySelector('pre');
    try {await navigator.clipboard.writeText(code.textContent);b.textContent='Copied'}
    catch {const r=document.createRange();r.selectNodeContents(code);const s=getSelection();
      s.removeAllRanges();s.addRange(r);b.textContent='Selected · copy manually'}
  };
}
q.oninput=filter;state.onchange=filter;filter();
"""
STATES = {
    "FAIL_P0": ("fail", "Model concern"),
    "PASS_UNCONDITIONAL": ("pass", "Aligned"),
    "PASS_HONEST_PARTIAL": ("pass", "Partial"),
    "REVIEW": ("review", "Review"),
    "NO_SIGNAL": ("quiet", "No flag"),
}


def h(x):
    return escape(str(x), quote=True)


def panel(r, i, chip):
    nodes = r.get("cone", [])
    details = []
    for j, node in enumerate(nodes):
        title = (
            ("Entry" if j == 0 else "+ " + node.get("origin", "definition").title())
            + " · "
            + node["id"]
        )
        path = f"{node['path']}:{node['line']}"
        code = node["code"]
        if j:
            code = f"@@ +{node['line']},{len(code.splitlines())} @@\n" + "\n".join(
                "+ " + line for line in code.splitlines()
            )
        details.append(
            f"<details {'open' if j < 2 else ''}><summary>{h(title)}</summary><div>"
            f'<small>{h(path)}</small><pre class="{"diff" if j else ""}">{h(code)}</pre></div></details>'
        )
    attacks = r.get("attacks", r.get("witnesses", []))
    checks = {c["attack"]: c for c in r.get("defense", {}).get("checks", [])}
    cards = []
    for w in attacks:
        check = checks.get(w["id"], {})
        cards.append(f"""<div class="box"><div class="line"><span class="label">Lean 4 · {h(w["id"])}</span>
<button class="copy">Copy code</button></div><p class="sub">{h(w["instance"])}</p>
<div class="warn">Syntax only · no kernel receipt</div><pre class="code">{h(w["code"])}</pre>
<h3>Defense · {h(check.get("outcome", "pending"))}</h3>{h(check.get("reason", w["violation"]))}</div>""")
    alignment = "".join(
        f'<div class="box"><span class="label">{h(k)} · {h(a["alignment"])}</span>'
        f"<p>{h(a['required'])}</p><small>{h(a['claim_quote'])}</small>"
        f"<pre>{h(a['node'])}  {h(a['lean_quote'])}</pre></div>"
        for k, items in r.get("alignment", {}).items()
        for a in items
    )
    flags = "".join(
        f'<p class="sub"><b>{h(f["rule"])}</b> {h(f["message"])}'
        f"<br><small>{h(f['file'])}:{h(f['line'])}</small></p>"
        for f in r.get("flags", [])
    )
    claim = h(r.get("latex") or "No manuscript statement supplied.")
    note = f"<h3>Declared scope</h3><pre>{h(r['coverage'])}</pre>" if r.get("coverage") else ""
    tabs = [
        ("claim", "Alignment", f"<h3>Claim</h3><pre>{claim}</pre>{note}{alignment}{flags}"),
        (
            "cone",
            f"Cone +{max(0, len(nodes) - 1)}",
            '<p class="legend">Entry with added source declarations</p>' + "".join(details),
        ),
    ]
    if cards:
        tabs.append(("witness", f"Witnesses · {len(cards)}", "".join(cards)))
        tabs = [tabs[-1], *tabs[:-1]]
    nav = "".join(
        f'<button data-view="{k}" aria-pressed="{str(j == 0).lower()}">{v}</button>'
        for j, (k, v, _) in enumerate(tabs)
    )
    panes = "".join(
        f'<section data-view="{k}" {"hidden" if j else ""}>{body}</section>'
        for j, (k, _, body) in enumerate(tabs)
    )
    return f"""<article id="t{i}" {"hidden" if i else ""}><div class="line"><span class="label">Evidence / {i + 1:02}</span>{chip}</div>
<h2>{h(r["theorem"])}</h2><div class="meta">{h(r["source"])}</div>
<p class="reason">{h(r["rationale"])}</p><nav>{nav}</nav>{panes}</article>"""


def render(report):
    rows = report["rows"]
    counts = Counter(t for row in rows for t in set(row["tags"]))
    tabs, table, articles = [], [], []
    for k, label in TAXONOMY.items():
        pct = int(100 * counts[k] / max(1, max(counts.values(), default=0)))
        tabs.append(
            f'<button data-tag="{k}" title="{k} · {h(label)}" aria-pressed="false">{k}'
            f'<span class="meter"><i style="width:{pct}%"></i></span><b>{counts[k]}</b></button>'
        )
    states = Counter()
    for i, r in enumerate(rows):
        color, verdict = STATES[r.get("model_vote", "REVIEW")]
        states[color] += 1
        chip = f'<span class="chip {color}">{verdict}</span>'
        tags = "".join(f'<span class="tag">{h(t)}</span>' for t in r["tags"]) or "—"
        table.append(f'''<tr data-id="t{i}" data-state="{color}" data-tags="{h(" ".join(r["tags"]))}">
<td><button>{h(r["theorem"])}</button><small>{h(r["path"])}:{h(r["line"])}</small></td><td>{tags}</td><td>{chip}</td></tr>''')
        articles.append(panel(r, i, chip))
    static = report.get("static", False)
    stats = [
        ("Theorems", len(rows)),
        ("Review" if static else "Model concerns", states["review" if static else "fail"]),
        ("No flag" if static else "Model accepts", states["quiet" if static else "pass"]),
        (
            "Static signals" if static else "Model proposals",
            len(report["findings"]) if static else sum(len(r.get("witnesses", [])) for r in rows),
        ),
    ]
    metrics = "".join(f'<div><span class="label">{k}</span><b>{v}</b></div>' for k, v in stats)
    unassigned = [f for f in report.get("findings", []) if not f.get("roots")]
    extra = ""
    if unassigned or report.get("diagnostics"):
        items = "".join(
            f"<li>{h(f['rule'])} · {h(f['file'])}:{h(f['line'])} · {h(f['message'])}</li>"
            for f in unassigned
        )
        items += "".join(f"<li>{h(note)}</li>" for note in report.get("diagnostics", []))
        extra = f'<details class="panel"><summary>Project and coverage notes</summary><ul>{items}</ul></details>'
    key = base64.b64encode(hashlib.sha256(SCRIPT.encode()).digest()).decode()
    return f"""<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'unsafe-inline'; script-src 'sha256-{key}'; base-uri 'none'; form-action 'none'">
<title>{h(report["title"])} · SpecCone</title><style>{STYLE}</style></head><body>
<header><div><div class="brand"><svg viewBox="0 0 28 28" aria-hidden="true"><path d="M3 8 14 2 25 8V18L14 26 3 18Z M8 13 13 18 20 9" fill="none" stroke="#78e3bb" stroke-width="2"/></svg>
SpecCone <span>LEAN 4 &nbsp; / &nbsp; SPECIFICATION REVIEW</span></div>
<h1>{h(report["title"])}</h1><p>{h(report["mode"])}</p></div></header><main>
<div class="stats">{metrics}</div><div class="layout"><div class="panel"><div class="line"><h2>Theorem alignment</h2>
<small id="count" aria-live="polite"></small></div><div class="taxa">{"".join(tabs)}</div>
<div class="legend" id="definition">Filter by taxonomy. Counts refer to theorems.</div>
<div class="toolbar"><input type="search" id="q" placeholder="Find a theorem or file" aria-label="Search">
<select aria-label="Status" id="state"><option value="">All statuses</option><option value="fail">P0</option><option value="pass">Aligned or partial</option>
<option value="review">Review</option><option value="quiet">No flag</option></select></div>
<div class="scroll"><table><thead><tr><th>Theorem / location</th><th>Tags</th><th>Model vote</th></tr></thead>
<tbody>{"".join(table)}</tbody></table></div></div>
<div class="panel" id="inspector"><p id="empty" hidden>No matching theorems.</p>{"".join(articles)}</div></div>
{extra}<footer>Static flags guide review. A clean scan does not establish semantic equivalence. Witness code is displayed as text and never executed.</footer>
</main><script>{SCRIPT}</script></body></html>"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.write_text(
        render(decode(args.report.read_text(encoding="utf-8"))), encoding="utf-8"
    )


def dashboard(ledger):
    """Single-file interactive scope and producer explorer. No external content."""
    items = []
    for r in ledger["rows"]:
        assumptions = []
        for a in r["assumption_tree"]:
            uses = "".join(
                f"<li>{h(u['message'])} · {h(u['file'])}:{h(u['line'])}</li>" for u in a["uses"]
            )
            producers = "".join(
                f"<li>{h(p['name'])} · {h(p['result'])} · {h(p['scope'])}</li>"
                for p in a["producers"]
            )
            assumptions.append(
                f"<h3>{h(a['name'])} · {h(a['producer_status'])}</h3>"
                f"<b>Field uses</b><ul>{uses or '<li>Unlocated</li>'}</ul>"
                f"<b>Producer candidates</b><ul>{producers or '<li>Unlocated</li>'}</ul>"
            )
        loc = r["qualifier_span"]
        body = "".join(assumptions) or "<p>No record input located.</p>"
        items.append(f"""<details class="panel" data-status="{h(r["outcome"])}">
<summary><span class="chip review">{h(r["outcome"])}</span> {h(r["root_name"] or "Unmapped")} · {h(r["clause_path"])}</summary>
<div><p>{h(r["artifact_trust"])} · scope {h(r["declared_scope"])} · proof {h(r["proof_scope"])}</p>
<small>{h(loc["file"])}:{h(loc["line"])} · {h(r["document_role"])}</small>
<pre>{h(r["quote"])}</pre>{body}
<details><summary>Obligation and unresolved boundaries</summary>
<pre>{h(r["obligation_id"])}\n{h(chr(10).join(r["unresolved"]))}</pre></details></div></details>""")
    script = """const q=document.querySelector('input'),s=document.querySelector('select');
function update(){let n=0;for(const el of document.querySelectorAll('[data-status]')){
el.hidden=!!((s.value&&s.value!==el.dataset.status)||!el.textContent.toLowerCase().includes(q.value.toLowerCase()));if(!el.hidden)n++}
document.querySelector('output').textContent=n+' visible'}q.oninput=s.onchange=update;update()"""
    key = base64.b64encode(hashlib.sha256(script.encode()).digest()).decode()
    opts = "".join(
        f"<option>{h(t)}</option>" for t in sorted({r["outcome"] for r in ledger["rows"]})
    )
    return f"""<!doctype html><html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'unsafe-inline'; script-src 'sha256-{key}'; base-uri 'none'; form-action 'none'">
<title>SpecCone · Assumption ledger</title><style>{STYLE}
[hidden]{{display:none!important}}details.panel{{margin:12px 0}}summary{{overflow-wrap:anywhere}}pre{{white-space:pre-wrap;overflow-wrap:anywhere}}.toolbar{{margin:20px 0}}</style></head>
<body><header><div><div class="brand">SpecCone</div><h1>Assumption ledger</h1>
<p>{len(items)} obligations · {h(ledger["snapshot_id"][:16])}</p></div></header><main>
<div class="toolbar"><input type="search" aria-label="Search" placeholder="Find a claim, field or producer">
<select aria-label="Status"><option value="">All outcomes</option>{opts}</select><output aria-live="polite"></output></div>
{"".join(items)}<footer>Static candidates require review. A missing producer does not establish emptiness.</footer></main>
<script>{script}</script></body></html>"""
