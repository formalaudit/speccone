---
title: SpecCone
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

**Static triage & Assumption Ledger only — not a substitute for kernel replay or human peer review.**

Open **Instant 4-Way Demo** to compare four versions of the same theorem. The first takes its conclusion from an input. The second builds the required record with `Nat.le_succ`. The third discloses the input. The fourth mentions a constructor at zero, discards it and returns a premise. Expand the source and three comparisons to see why the last case gets `dead_constructor_unlinked`. All four synthetic examples remain in `REVIEW`.

The example ships in the page. It needs no network calls after the page has loaded. Opening or waking a hosted Space still takes time.

## Try a project

- **Audit GitHub Repo URL** accepts a public GitHub repository URL and an optional branch or SHA in a separate field. Alternatively, choose a ZIP, tar or tar.gz file. Add companion TeX if useful. Download the Assumption Ledger as JSON, SARIF 2.1.0 findings or a Markdown summary.
- **Compare Two Versions (Diff)** takes two GitHub revisions or two local archives (25 MB combined). Leave the second URL empty for the same project. Expand a Semantic Cone to see statement dependencies, proof-only dependencies and candidate constructors. Use full commit SHAs to reproduce a comparison.
- **Paste Lean Snippet Sandbox** compares one theorem header to the expected text, including its binders. Try replacing the sample with `theorem nextBound (n : Nat) : n ≤ n + 1 := Nat.le_succ n`. Text matches cannot establish correctness. Complex syntax, implicit section parameters, macros and incomplete imports can defeat source matching.

A `P0_SIGNAL` is a review prompt. A `TRUST_BLOCK` indicates a trust issue such as a reachable placeholder. Neither result is a judgment about an author. No public rankings or persistent report links are created.

## Run a private preview

Use Python 3.10 or newer. No packages, Lean, Mathlib or account are needed for the local server. From this directory run

```sh
export OMP_NUM_THREADS=1
python3 local_server.py --check
python3 local_server.py --port 7860
```

The matching SpecCone CLI includes the same preview via `speccone web`. Open [127.0.0.1:7860](http://127.0.0.1:7860/). Ctrl+C ends the server. The preview only binds to IPv4 loopback. For sensitive input keep the tab local and use an archive or a snippet.

## Run the Gradio Space

This entire directory is the Space root. Keep the YAML header, `_speccone/` including its four snapshots, the CSS and JavaScript. No parent checkout, model, token or build script is required. The Gradio and Python versions are set in the [Spaces configuration](https://huggingface.co/docs/hub/spaces-config-reference). The hosted entrypoint uses Gradio Blocks mounted on FastAPI at port 7860. To test locally in a clean environment run

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python app.py
```

The Gradio launcher binds to loopback outside a Space and falls back to the standard library server if Gradio is missing locally. On Spaces, `SPACE_ID` selects the public listener. `PORT` overrides the default port.

Set `SPECCONE_GITHUB_URL` to `https://github.com/formalaudit/speccone` once the repository is public to enable **Star on GitHub**. To enable **Copy YAML**, set `SPECCONE_WORKFLOW_SHA` to the full 40-digit hexadecimal ID of a reviewed commit containing `.github/workflows/speccone-audit.yml` in that repository. The renderer checks the format offline. Without a valid pin, the dialog shows the local generator command and hides the copy button.

## What crosses the boundary

The selected server receives pasted text, files and URLs. GitHub receives public archive requests. Use only material you can share with that server. The app has no report database, user gallery, telemetry or code-execution backend. Downloads are generated from the current response in the browser. The hosting provider may keep its own access logs.

The reader interprets Lean as data. It never installs dependencies, runs project commands or compiles Lean or TeX. It reads eligible Lean sources, project manifests as bytes for provenance, optional anchored `speccone.json` document mappings, and supplied TeX or `paper/main.tex`. It skips build directories and `lakefile.lean` as proof sources. Mappings carry no review authority. Invalid mappings fail closed.

| Boundary | Limit |
| --- | --- |
| GitHub | Only the fixed codeload host via pinned public IP and verified TLS. No redirects, credentials or environment proxies. |
| Archive | 25,000,000 bytes on the wire and expanded, including tar framing. At most 1,500 entries including directories and 250,000 Lean lines. ZIP uses stored or deflated files. Links and special entries are rejected. |
| Text | 64,000 UTF-8 bytes per snippet, 4,096 per signature, 96,000 per companion TeX document. |
| Work | One serial Python analysis worker, 11.5 seconds for the whole job including both revisions. The parent stops the worker on timeout and reclaims the scratch directory. Linux workers have a 768 MiB virtual address limit. |
| Results | 1,024 ledger rows and 8 MB per response. The preview limits displayed rows. The browser receives the full accepted ledger. |
| Cache | Public archives only, in process memory. Up to six entries and 32 MB total. Reuse expires after 90 seconds. HTTP 403/429 pauses fresh GitHub requests for 60 seconds. |

For a public deployment, apply ingress rate and connection limits and a container memory limit. A single slow project can occupy the worker until the deadline. Downloaded evidence may contain source text or document excerpts.

## Interface and maintenance

The two servers share `GET /healthz`, `GET /api/showcase` and the following same-origin POST routes. Send a single Content-Length. Errors contain a short `error` string.

| Route | Body |
| --- | --- |
| `/api/audit` | JSON with `url`, optional `ref`, `tex_text` |
| `/api/diff` | JSON with `before_url`, `before_ref`, `after_url`, `after_ref`. Either ref may default to HEAD. |
| `/api/snippet` | JSON with `lean_code`, optional `expected_signature` |
| `/api/diff-upload` | `application/octet-stream` with a four-byte big-endian length of the first archive, then both archives in order. |
| `/api/upload` | `application/octet-stream` with a four-byte big-endian TeX length, UTF-8 TeX and the archive bytes. Use zero for no TeX. |

The public Python functions live in `engine_bridge.py`. Directory arguments are available only to local Python callers. Use the web entrypoints to enforce process and timeout limits on unknown inputs. The private `_speccone` package contains the MIT-licensed static modules of SpecCone 1.0.0 with package-relative imports and resource lookup. The CLI uses its own matching engine. To run the web suite from the parent checkout, install pytest in the Gradio environment and run `OMP_NUM_THREADS=1 python3 -m pytest -q tests/test_web_and_security.py`. The web tests use local archive fixtures in place of live GitHub downloads.
