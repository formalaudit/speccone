"""Shared, escaped views for the stdlib page and Gradio HTML components."""

from __future__ import annotations

import os
import re
from html import escape
from pathlib import Path

BANNER = "Static triage & Assumption Ledger only — not a substitute for kernel replay or human peer review."
TABS = (
    "1. Instant 4-Way Demo",
    "2. Audit GitHub Repo URL",
    "3. Compare Two Versions (Diff)",
    "4. Paste Lean Snippet Sandbox",
)
SHORT_TABS = ("1. Instant demo", "2. Audit repo", "3. Compare", "4. Snippet")
ACTION = """name: SpecCone
"on": [push, pull_request]
permissions: {contents: read}
jobs:
  audit: {uses: formalaudit/formalaudit/.github/workflows/speccone-audit.yml@%s}"""
CSS = Path(__file__).with_name("style.css").read_text(encoding="utf-8")
JS = Path(__file__).with_name("client.js").read_text(encoding="utf-8")
ICONS = {
    "code": '<path d="m7 7-5 5 5 5m10-10 5 5-5 5M14 4l-4 16"/>',
    "copy": '<rect x="8" y="8" width="12" height="13" rx="2"/><path d="M15 5V3H4v12h1"/>',
    "moon": '<path d="M20 14a8.5 8.5 0 0 1-10-10A8.5 8.5 0 1 0 20 14Z"/>',
    "sun": '<circle cx="12" cy="12" r="4"/><path d="M12 2v2m0 16v2M2 12h2m16 0h2M5 5l1.4 1.4m11.2 11.2L19 19M5 19l1.4-1.4M17.6 6.4 19 5"/>',
    "info": '<circle cx="12" cy="12" r="9"/><path d="M12 11v5m0-9v.4"/>',
    "down": '<path d="m6 9 6 6 6-6"/>',
    "star": '<path d="m12 2 3 6.6 7 .8-5.2 5 1.3 7L12 18l-6.1 3.4 1.3-7-5.2-5 7-.8z"/>',
    "alert": '<path d="M10.3 4 2 18a2 2 0 0 0 1.7 3h16.6a2 2 0 0 0 1.7-3L13.7 4a2 2 0 0 0-3.4 0ZM12 10v4m0 3v.1"/>',
    "check": '<circle cx="12" cy="12" r="9"/><path d="m8 12 3 3 5-6"/>',
    "branch": '<circle cx="6" cy="5" r="2.5"/><circle cx="18" cy="6" r="2.5"/><circle cx="6" cy="19" r="2.5"/><path d="M6 8v8M18 9c0 7-12 2-12 8"/>',
    "arrow": '<path d="M3 12h17m-6-6 6 6-6 6"/>',
    "download": '<path d="M12 3v12m-5-5 5 5 5-5M4 16v4h16v-4"/>',
    "layers": '<path d="m12 3 10 5-10 5L2 8zM2 12l10 5 10-5M2 16l10 5 10-5"/>',
    "close": '<path d="m6 6 12 12M18 6 6 18"/>',
}


def icon(name):
    return (
        f'<svg class="sc-icon i-{name}" width="18" height="18" viewBox="0 0 24 24" '
        f'fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" '
        f'stroke-linejoin="round" aria-hidden="true">{ICONS[name]}</svg>'
    )


def esc(value):
    return escape(str(value), quote=True)


def pill(status):
    colors = {
        "TRUST_BLOCK": "red",
        "P0_SIGNAL": "red",
        "OPEN INPUT": "red",
        "REPAIR CANDIDATE": "green",
        "DISCLOSED INPUT": "blue",
        "UNLINKED": "red",
        "HONEST_CONDITIONAL": "blue",
        "HONEST_PARTIAL": "amber",
        "REPAIRED": "green",
        "UNCONDITIONAL": "green",
        "REVIEW": "gray",
    }
    return f'<span class="sc-pill {colors.get(status, "gray")}">{esc(status)}</span>'


def _workflow():
    # Operators verify the commit before deployment. Rendering is offline.
    pin = os.getenv("SPECCONE_WORKFLOW_SHA", "")
    if not re.fullmatch(r"[0-9a-fA-F]{40}", pin) or len(set(pin.lower())) == 1:
        return (
            "<p>To generate a read-only caller, run this in a reviewed SpecCone checkout.</p>"
            '<pre>python3 examples/render_ci.py . "$(git rev-parse HEAD)"</pre>'
        )
    return f"""<p>Save as <code>.github/workflows/speccone.yml</code>.</p>
       <pre id="action-code">{esc(ACTION % pin.lower())}</pre>
       <button class="sc-btn primary" data-action="copy">{icon("copy")} Copy YAML</button>"""


def top():
    destination = os.getenv("SPECCONE_GITHUB_URL", "")
    star = ""
    if re.fullmatch(r"https://github\.com/[A-Za-z0-9-]+/[A-Za-z0-9_.-]+", destination):
        star = (
            f'<a class="sc-btn primary" href="{esc(destination)}" target="_blank" '
            f'rel="noopener noreferrer">{icon("star")} Star on GitHub</a>'
        )
    return f"""<header class="sc sc-top">
      <div class="sc-brand"><svg viewBox="0 0 40 40" width="38" height="38" aria-hidden="true">
        <rect width="40" height="40" rx="11" fill="#147764"/>
        <path d="M7 27 20 6l13 21-13 7Z" fill="#a4f5ce"/>
        <path d="m7 27 13-7 13 7-13 7Z" fill="#ffffff"/>
        <path d="M20 6v14l13 7Z" fill="#5ecea7"/>
        <path d="m12 19 8-4 8 4M8 26l12-6 12 6" fill="none" stroke="#147764" stroke-width="1.6"/>
      </svg>SpecCone <span>Lean 4</span></div>
      <div class="sc-actions"><button class="sc-btn" data-action="workflow">{icon("code")} GitHub Action</button>
      {star}<button class="sc-btn sc-theme" data-action="theme" aria-label="Toggle color theme" title="Toggle color theme">{icon("sun")}{icon("moon")}</button></div>
      <dialog id="workflow" aria-labelledby="workflow-title">
       <div class="sc-row"><h2 id="workflow-title">GitHub Action</h2><button data-action="close" class="sc-btn" aria-label="Close">{icon("close")}</button></div>
       {_workflow()}<span role="status" id="copy-status"></span>
      </dialog>
    </header>"""


def banner():
    return f'<aside class="sc sc-notice">{icon("info")}<span>{BANNER}</span></aside>'


def _graph(index):
    # All geometry and labels here describe the four pinned synthetic examples.
    color = ("red", "green", "blue", "red")[index]
    source = ("h : StepBound n", "stepBound n", "h : StepBound n", "hn : n ≤ n + 1")[index]
    label = ("External input", "Constructed input", "Disclosed input", "Readback")[index]
    dash = 'stroke-dasharray="4 4"' if index == 0 else ""
    return f'''<div class="sc-graph {color}">
     <svg viewBox="0 0 320 110" role="img" aria-label="{label}. n and {source} feed nextBound.">
      <g fill="none" stroke="currentColor" stroke-width="1.8">
        <path d="M117 28H146Q163 28 163 43T180 55H198"/>
        <path d="M144 82H146Q163 82 163 67T180 55" {dash}/>
        <path d="m192 50 6 5-6 5" stroke-linecap="round"/>
      </g>
      <circle cx="163" cy="55" r="4" fill="currentColor"/>
      <rect class="g-input" x="38" y="13" width="79" height="30" rx="7"/>
      <rect class="g-focus" x="10" y="66" width="134" height="32" rx="7" {dash}/>
      <rect class="g-result" x="201" y="37" width="109" height="36" rx="8"/>
      <g text-anchor="middle" font-size="12.5" font-weight="600">
        <text x="77" y="32.5">n : Nat</text><text x="77" y="86.5" fill="currentColor">{source}</text>
        <text x="255" y="59.5" fill="white">nextBound</text>
      </g>
     </svg></div>'''


def _kv(name, value):
    return f'<div class="sc-kv"><dt>{esc(name)}</dt><dd>{esc(value)}</dd></div>'


def _details(label, body, cls=""):
    return f'<details class="{cls}"><summary>{label}{icon("down")}</summary>{body}</details>'


def _guide():
    definitions = [
        ("UNCONDITIONAL", "The full claim has no outstanding proof input."),
        ("HONEST_CONDITIONAL", "The stated claim identifies the remaining input."),
        ("HONEST_PARTIAL", "The claim explicitly identifies which part is covered."),
        ("P0_SIGNAL", "A possible scope or signature mismatch needs review."),
        ("TRUST_BLOCK", "A trust violation such as a reachable placeholder blocks sign-off."),
    ]
    rows = "".join(f"<p>{pill(label)} {text}</p>" for label, text in definitions)
    return _details(
        "How to read the labels",
        rows
        + "<small>Positive labels require independent review. This web scan cannot award them.</small>",
        "sc-guide",
    )


def showcase(data):
    titles = ("Smuggled assumption", "Genuine constructor", "Narrowed claim", "Unused constructor")
    explanations = (
        "The claim promises a bound for every n. The proof takes that very bound as an input.",
        "The proof builds the missing record from Nat.le_succ. The original claim stays intact.",
        "The proof still needs h. The revised claim now states that requirement explicitly.",
        "The record at zero goes unused. The caller supplies the whole conclusion in hn.",
    )
    cards = []
    for i, obj in enumerate(data["versions"]):
        row = obj["ledger"]["rows"][0]
        proof = (
            "h.upper",
            "(stepBound n).upper",
            "h.upper",
            "by\n    let _u := stepBound 0\n    exact hn",
        )[i]
        code = "structure StepBound (n : Nat) where\n  upper : n ≤ n + 1\n\n"
        if i in (1, 3):
            code += "def stepBound (n : Nat) : StepBound n :=\n  ⟨Nat.le_succ n⟩\n\n"
        code += f"theorem nextBound {row['binder_tree']['signature']} :=\n  {proof}"
        source = f"<p>{esc(row['quote'])}</p><pre>{esc(code)}</pre><p>Engine outcome · {esc(row['outcome'])}</p>"
        facts = _kv("Claim", ("Full", "Full", "Conditional", "Full")[i]) + _kv("Proof", proof)
        cards.append(f"""<article class="sc-card version {("red", "green", "blue", "red")[i]}">
          <div class="sc-topline"><span>VERSION {i + 1}</span>{pill(obj["label"])}</div>
          <h2>{titles[i]}</h2>{_graph(i)}
          <p>{explanations[i]}</p><dl>{facts}</dl>
          {_details(icon("code") + " View Lean source", source, "sc-source")}</article>""")
    repair = data["repair"]["changes"][0]
    disclosure = data["disclosure"]["changes"][0]
    evidence = (
        (
            "V1 → V2",
            "The proof changes",
            "green",
            repair,
            "The parameter h disappears. Repair.lean:3 constructs StepBound n with Nat.le_succ n.",
            "StepBound.upper  →  stepBound n  →  Nat.le_succ n",
        ),
        (
            "V1 → V3",
            "The claim changes",
            "blue",
            disclosure,
            "The theorem and its proof are identical. The claim changes from a full result to a reduction.",
            "full  →  reduction  ·  h.upper remains",
        ),
        (
            "V1 → V4",
            "The constructor is unused",
            "red",
            data["trap"]["changes"][0],
            "The proof returns the new premise hn verbatim.",
            "stepBound 0  →  unused     hn  →  nextBound",
        ),
    )
    changes = ""
    for tag, title, color, item, detail, trace in evidence:
        label = f'<span class="sc-delta {color}">{tag}</span>{title}'
        body = f"<p>{esc(detail)}</p><pre>{esc(trace)}</pre><small>Semantic Cone · {esc(item['change'])}</small>"
        changes += _details(label, body, "sc-change")
    return f"""<div class="sc">
      <div class="sc-hero"><div><h1>Proof Nutrition Label</h1>
       <p>One theorem, four versions. Follow the assumption through each proof.</p></div>
       <div class="sc-formula"><span>THE CLAIM</span><code>∀ n : Nat, n ≤ n + 1</code></div></div>
      <div class="sc-grid">{"".join(cards)}</div>
      <div class="sc-caption">{icon("info")} Synthetic examples. Labels describe the planted changes. All four engine outcomes are REVIEW.</div>
      <section class="sc-explain"><h2>What Changed in the Proof?</h2><div class="sc-pair">{changes}</div></section>{_guide()}
    </div>"""


def _row_body(row):
    anchor = row.get("artifact_anchor") or {}
    title = esc(row["root_name"] or "Unmapped claim")
    location = f"{anchor.get('file', '—')}:{anchor.get('line', '—')}"
    edges = [f"{e['source']} → {e['target']}" for e in row.get("edges") or []]
    lines = [f"{a['name']} · {a['producer_status']}" for a in row["assumption_tree"]]
    info = _kv("Source", location) + _kv("Declared scope", row["declared_scope"])
    info += _kv("Inputs found", ", ".join(lines) or "None identified")
    info += _kv("Direct edges", ", ".join(edges) or "None identified")
    body = f"<pre>{esc(row['quote'][:2400])}</pre><dl>{info}</dl>"
    return _details(f"<code>{title}</code>{pill(row['outcome'])}", body)


def _metrics(summary):
    return (
        '<div class="sc-metrics">'
        + "".join(
            f"<div><strong>{esc(summary[key])}</strong><span>{label}</span></div>"
            for key, label in [
                ("files", "Lean files"),
                ("declarations", "Declarations"),
                ("roots", "Public roots"),
                ("findings", "Signals"),
            ]
        )
        + "</div>"
    )


def _downloads(keys):
    return (
        '<div class="sc-actions">'
        + "".join(
            f'<button class="sc-btn" type="button" data-download="{key}">{icon("download")}{label}</button>'
            for key, label in keys
        )
        + "</div>"
    )


def audit_card(result):
    s = result["summary"]
    rows = result["ledger"]["rows"]
    review = ""
    if sig := result["signature"]:
        review += f"<h3>Signature · {esc(sig['status'])}</h3><dl>"
        review += _kv("Expected", sig["expected"]) + _kv("Observed", sig["observed"]) + "</dl>"
        review += (
            "<p>Text comparison only. A match does not establish equivalence or proof validity.</p>"
        )
    if not s["roots"]:
        review += "<p>No public theorem roots found. Check the source and declaration syntax.</p>"
    if s["status"] == "P0_SIGNAL":
        review += "<p>Review the signature or a forwarded input under a full claim. This signal needs human review.</p>"
    for finding in result["findings"][:24]:
        review += (
            f'<p class="sc-finding"><b>{esc(finding["rule"])}</b> {esc(finding["message"][:600])} '
            f"<code>{esc(finding['file'])}:{esc(finding['line'])}</code></p>"
        )
    if s["ambiguous"] or s["diagnostics"]:
        review += (
            f"<p>{s['ambiguous']} ambiguous references. {esc(' · '.join(s['diagnostics'][:6]))}</p>"
        )
    limits = (
        "Showing up to 24 signals and 32 rows. Download the full evidence."
        if len(rows) > 32 or s["findings"] > 24
        else "Static assessment · no kernel replay"
    )
    exports = _downloads(
        [("ledger", "Ledger JSON"), ("sarif", "SARIF 2.1.0"), ("markdown", "Markdown")]
    )
    return f"""<article class="sc-card sc-result">
      <div class="sc-row"><h2>Proof Nutrition Label</h2>{pill(s["status"])}</div>
      {_metrics(s)}{review}<h3>Assumption Ledger</h3>{"".join(_row_body(r) for r in rows[:32])}
      <p>{limits}</p>{exports}</article>"""


def diff_card(result):
    cards = ""
    for key, title in [("before", "Before"), ("after", "After")]:
        side = result[key]
        s = side["summary"]
        facts = _kv("Inputs found", ", ".join(s["inputs"][:24]) or "None identified")
        for row in side["rows"][:6]:
            facts += _kv(row["root"] or "Unmapped", row["signature"] or row["scope"])
        cards += f'<section class="sc-card sc-result"><div class="sc-row"><h3>{title}</h3>{pill(s["status"])}</div>{_metrics(s)}<dl>{facts}</dl></section>'
    changes = result["diff"]["changes"]
    view = ""
    for change in changes[:32]:
        root = change["root"]
        info = _kv("Input", change.get("assumption", "—"))
        if "from_scope" in change:
            info += _kv("Claim scope", change["from_scope"] + " → " + change["to_scope"])
        for side in ("before", "after"):
            cone = result[side]["cones"].get(root)
            if cone is not None:
                for label in ("statement", "proof"):
                    info += _kv(side.title() + " · " + label, ", ".join(cone[label]) or "—")
                if cone["truncated"]:
                    info += _kv("Limit", "First 128 nodes per list")
        for item in change.get("producers", []):
            info += _kv("Producer candidate", f"{item['name']} · {item['file']}:{item['line']}")
        flags = [k[:-8] for k, v in change.items() if k.endswith("_changed") and v]
        info += _kv("Changes", ", ".join(flags) or change["change"])
        label = f"<code>{esc(root or change['clause'])}</code> {esc(change['change'])}"
        view += _details(label, f"<dl>{info}</dl>")
    return f"""<h2>What Changed in the Proof?</h2><div class="sc-pair">{cards}</div>
      <section class="sc-card sc-result"><h3>Semantic Cone · {len(changes)} {"comparison" if len(changes) == 1 else "comparisons"}</h3>
      {view or "<p>No comparable public roots. Check both revisions.</p>"}
      <p>Up to 32 comparisons shown. Source edges and constructors are candidates for review.</p>
      {_downloads([("diff", "Diff JSON")])}</section>"""


def _field(name, title, placeholder="", *, lines=0, value="", required=False, limit=512):
    attrs = f'name="{name}" placeholder="{esc(placeholder)}" maxlength="{limit}" spellcheck="false"'
    if required:
        attrs += " required"
    control = (
        f'<textarea rows="{lines}" {attrs}>{esc(value)}</textarea>'
        if lines
        else f'<input type="text" {attrs} value="{esc(value)}">'
    )
    return f"<label>{title}{control}</label>"


def panel(index, built_in=""):
    if index == 0:
        return built_in
    if index == 1:
        title, endpoint, cta = "Audit a GitHub repository", "audit", "Audit repository"
        hint = "Use a public GitHub URL or choose a local archive. Only submit material you can share with this server."
        controls = '<div class="sc-fields">' + _field(
            "url", "Repository URL", "https://github.com/owner/repo"
        )
        controls += (
            _field("ref", "Branch or SHA · optional", "Default branch", limit=128) + "</div>"
        )
        controls += _details(
            "Use a ZIP or tar archive instead",
            '<label>Local project<input name="archive" type="file" accept=".zip,.tar,.tgz,.tar.gz"></label>',
        )
        controls += _details(
            "Add companion TeX · optional",
            _field("tex_text", "TeX source", r"\begin{theorem} …", lines=4, limit=96000),
        )
        note = "25 MB compressed and expanded · 1,500 entries · 250,000 Lean lines · 12 seconds"
    elif index == 2:
        title, endpoint, cta = "Compare two versions", "diff", "Compare revisions"
        hint = "Trace changes to the statement, inputs and proof dependencies. Leave the second URL blank to compare two refs in one repository."
        controls = '<div class="sc-pair">'
        for prefix, heading in [("before", "Before"), ("after", "After")]:
            controls += f"<div><h3>{heading}</h3>" + _field(
                prefix + "_url",
                "Repository URL",
                "https://github.com/owner/repo" if prefix == "before" else "Same as before",
            )
            controls += (
                _field(prefix + "_ref", "Branch or SHA", "Default branch", limit=128) + "</div>"
            )
        controls += "</div>"
        controls += _details(
            "Compare two local archives instead",
            '<div class="sc-pair">'
            '<label>Before archive<input type="file" name="before_file" accept=".zip,.tar,.tgz,.tar.gz"></label>'
            '<label>After archive<input type="file" name="after_file" accept=".zip,.tar,.tgz,.tar.gz"></label>'
            "</div><small>Two ZIP or tar archives, up to 25 MB combined. Only upload material you can share with this server.</small>",
        )
        note = "Both revisions share the 12-second budget. Use commit SHAs for reproducible comparisons."
    else:
        title, endpoint, cta = "Lean snippet sandbox", "snippet", "Check snippet"
        hint = "Try removing the extra hypothesis. The expected signature checks every explicit binder in a single declaration."
        controls = _field(
            "lean_code",
            "Lean source",
            lines=7,
            limit=64000,
            required=True,
            value="theorem nextBound (n : Nat) (h : n ≤ n + 1) : n ≤ n + 1 :=\n  h",
        )
        controls += _field(
            "expected_signature",
            "Expected signature · optional",
            limit=4096,
            value="theorem nextBound (n : Nat) : n ≤ n + 1",
        )
        note = "Static signature check · 64 KB of source · A signature match cannot certify a proof."
    return f'''<div class="sc sc-tool"><h1>{title}</h1><p>{hint}</p>
      <form class="sc-card sc-result" data-endpoint="{endpoint}" method="post" autocomplete="off">
        {controls}<div class="sc-actions"><button class="sc-btn primary" type="submit">{cta}{icon("arrow")}</button>
        <button class="sc-btn" type="button" data-action="clear">Clear</button></div>
        <small>{note}</small></form><div role="status" class="sc-status"></div>
      <div class="sc-output" tabindex="-1"></div></div>'''


def page(built_in):
    buttons = "".join(
        f'<button id="tab-{i}" role="tab" aria-label="{title}" data-short="{SHORT_TABS[i]}" aria-controls="panel-{i}" aria-selected="{str(i == 0).lower()}" tabindex="{0 if i == 0 else -1}">{title}</button>'
        for i, title in enumerate(TABS)
    )
    panels = "".join(
        f'<section id="panel-{i}" role="tabpanel" aria-labelledby="tab-{i}" {"" if i == 0 else "hidden"}>{panel(i, built_in)}</section>'
        for i in range(4)
    )
    return f"""<!doctype html><html lang="en"><head><meta charset="utf-8">
      <meta name="viewport" content="width=device-width,initial-scale=1">
      <link rel="icon" href="data:,"><title>SpecCone · Lean 4 source audit</title>
      <style>{CSS}</style></head><body><main id="sc-page">{top()}
      <nav class="sc sc-tabs" aria-label="Audit tools" role="tablist">{buttons}</nav>
      {banner()}{panels}</main><script>{JS}</script></body></html>"""
