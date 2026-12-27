---
title: SpecCone — Lean 4 Proof Audit
emoji: 🔎
colorFrom: green
colorTo: blue
sdk: gradio
sdk_version: "6.34.0"
python_version: "3.13"
app_file: app.py
pinned: false
license: mit
short_description: Trace Lean 4 assumptions and compare proof revisions.
tags:
  - lean4
  - formal-verification
  - static-analysis
---

# SpecCone

[Open the live demo](https://huggingface.co/spaces/QianPeng01/speccone-lean4-proof-audit) · [GitHub](https://github.com/formalaudit/speccone) · [PyPI](https://pypi.org/project/speccone/) · [Paper](https://doi.org/10.5281/zenodo.25654681)

In **Instant 4-Way Demo**, compare the second and fourth proofs of `n ≤ n + 1`. Both call `stepBound`. The second uses `stepBound n`, while the fourth discards `stepBound 0` and returns the caller’s premise. Expand the diff to see why SpecCone reports `dead_constructor_unlinked`.

## Try your own code

- **Audit GitHub Repo URL** accepts a public repository and an optional branch or commit. You can also upload a ZIP, tar or tar.gz archive and companion TeX. Download a JSON ledger, a SARIF 2.1.0 report or a Markdown summary.
- **Compare Two Versions (Diff)** takes two GitHub revisions or two archives (25 MB combined). Leave the second URL blank for the same repository. Use full commit hashes to reproduce a comparison. Expand a Semantic Cone to see which dependencies occur only in the proof.
- **Paste Lean Snippet Sandbox** compares the theorem header and its binders with the expected signature. Try `theorem nextBound (n : Nat) : n ≤ n + 1 := Nat.le_succ n` and then add a premise.

`P0_SIGNAL` marks a finding to review. `TRUST_BLOCK` points to a trust issue such as a reachable placeholder.

## Run locally

With Python 3.10+ and SpecCone installed, run `speccone web`. To use the standalone server from this directory, run

```sh
export OMP_NUM_THREADS=1
python3 local_server.py --check
python3 local_server.py --port 7860
```

Open `http://127.0.0.1:7860/`. The server listens on IPv4 loopback. For private work, use a local archive or snippet. Press Ctrl+C to stop the server.

## Deploy the Gradio Space

Use this directory as the Space root, including the YAML header, `_speccone/`, snapshots, CSS and JavaScript. The [Spaces configuration](https://huggingface.co/docs/hub/spaces-config-reference) pins Python and Gradio. Test the Gradio app locally with

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python app.py
```

The launcher mounts Gradio Blocks on FastAPI. It binds to loopback locally and uses the public listener when Spaces sets `SPACE_ID`. Set `PORT` to override 7860. If Gradio is missing locally, the launcher starts the standard library server.

| Button | Configuration |
| --- | --- |
| **Star on GitHub** | Set `SPECCONE_GITHUB_URL` to `https://github.com/formalaudit/speccone`. |
| **Copy YAML** | Set `SPECCONE_WORKFLOW_SHA` to the full 40-character SHA of a reviewed commit containing `.github/workflows/speccone-audit.yml`. The renderer checks the format offline and shows the local generator command if the pin is missing or malformed. |

## Data handling and limits

The selected server receives snippets, uploads and URLs. GitHub receives public archive requests. The browser builds downloads from the current response, which can include excerpts of source and documents. The app keeps no report database or telemetry. The host may keep access logs.

The static reader treats Lean and TeX as data. It skips build directories and `lakefile.lean` as proof sources, records manifest bytes for provenance and reads supplied TeX or `paper/main.tex`. Optional `speccone.json` mappings locate claims. Invalid mappings stop the scan. The app runs no project commands or kernel replay. Macros, implicit section parameters and missing imports can affect source matches.

| Boundary | Limit |
| --- | --- |
| GitHub | Only the fixed codeload host via pinned public IP and verified TLS. No redirects, credentials or environment proxies. |
| Archive | 25,000,000 bytes on the wire and expanded, including tar framing. At most 1,500 entries including directories and 250,000 Lean lines. ZIP uses stored or deflated files. Links and special entries are rejected. |
| Text | 64,000 UTF-8 bytes per snippet, 4,096 per signature, 96,000 per companion TeX document. |
| Work | One serial Python analysis worker, 11.5 seconds for the whole job including both revisions. The parent stops the worker on timeout and reclaims the scratch directory. Linux workers have a 768 MiB virtual address limit. |
| Results | 1,024 ledger rows and 8 MB per response. The preview limits displayed rows. The browser receives the full accepted ledger. |
| Cache | Public archives only, in process memory. Up to six entries and 32 MB total. Reuse expires after 90 seconds. HTTP 403/429 pauses fresh GitHub requests for 60 seconds. |

For a public deployment, apply ingress rate and connection limits and a container memory limit. A single slow project can occupy the worker until the deadline.

## Interface and maintenance

The two servers share `GET /healthz`, `GET /api/showcase` and the following same-origin POST routes. Send a single Content-Length. Errors contain a short `error` string.

| Route | Body |
| --- | --- |
| `/api/audit` | JSON with `url`, optional `ref`, `tex_text` |
| `/api/diff` | JSON with `before_url`, `before_ref`, `after_url`, `after_ref`. Either ref may default to HEAD. |
| `/api/snippet` | JSON with `lean_code`, optional `expected_signature` |
| `/api/diff-upload` | `application/octet-stream` with a four-byte big-endian length of the first archive, then both archives in order. |
| `/api/upload` | `application/octet-stream` with a four-byte big-endian TeX length, UTF-8 TeX and the archive bytes. Use zero for no TeX. |

Use the HTTP routes for untrusted inputs so that worker limits apply. Only local Python callers can pass directories to `engine_bridge.py`. The Space bundles SpecCone 1.2.0’s static modules in `_speccone/`.

To test both servers, install pytest in the Gradio environment and run `OMP_NUM_THREADS=1 python3 -m pytest -q tests/test_web_and_security.py` from the SpecCone repository root. The tests use local archive fixtures.
