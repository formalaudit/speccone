# Threat model

Treat analyzed sources, TeX, archives, exports, model replies and project-supplied reports as untrusted. The source reader skips symlinks and build directories and streams regular Lean archive members without extraction. It caps per-file and aggregate source sizes. Run untrusted or very large input in a resource-limited worker. The export reader expects a complete finite stream and can consume substantial memory. Clean truncation at a declaration boundary cannot always be detected without an independently pinned manifest.

Default scans run neither project code nor model inference. The workflow separates caller and auditor checkouts, disables persisted Git credentials and emits only counts in the summary. SARIF contains declaration labels and relative paths. Review artifacts for sensitive names before publishing. HTML displays escaped evidence with a local script hash and no external resources. A ledger or dossier can include original text.

Use hosted or local model adapters only with authorized material. Hosted calls require explicit network opt-in. A local provider command is a trusted executable supplied by the operator. Rollout scoring only reads the candidate. Never run checker code, replay callbacks, review providers or environment configuration supplied by an untrusted project.

The release and review APIs are for an independently controlled process. Hashes bind bytes and do not prove authorship. A separate authority must authenticate reviewer identities, replay service, protected target list and initial reference. No signature infrastructure, sandbox, Lean installation or remote replay service ships with SpecCone.

The optional accelerator runs only a locally built, source-keyed executable in the operator's home cache. Protect that directory, the compiler and dynamic libraries. Never share the cache with an untrusted checkout. The source digest selects a build and cannot authenticate a replaced executable. Force `SPECCONE_IR_BACKEND=python` to disable automatic native loading. Native input errors stop the scan. The binary uses native-endian temporary columns, 32-bit indices, records smaller than 2 MiB and a 300-second subprocess limit. Use the Python backend for larger valid records. Neither backend establishes kernel acceptance.

The companion receipt format carries an externally observed exit code and a separate global axiom inventory. No project-supplied JSON, manifest, rename map, reviewer label or imported theorem grants release authority. Run the optional action from a separately pinned, trusted checkout.

## Automatic export

Only enable `scan --export auto` or `scan(path, export="auto")` for a trusted project and toolchain. Lake can run build scripts, load plugins, download dependencies and write files. Keep the choice under operator control. For a file literally named `auto`, pass `--export ./auto` or a Python `Path`. The web handlers, review hook and local typeclass index stay static. The standalone Space omits the execution module.

The version probe, build and export share a 120-second default deadline. A timeout stops the process group on POSIX and the direct child elsewhere. The reader has separate resource limits. Check diagnostics before sharing them. They can contain up to 4 KiB of stderr per command.

Keep `~/.cache/speccone/exports` private. The key covers scanned sources, Lake configuration and lock file, toolchain file, selected roots and modules, and exporter bytes and version output. A hit still probes the exporter. Checksums detect corruption, but anyone who can replace both files can forge a cache entry. Use a fresh `--export-cache` directory after changes to external path dependencies or other untracked build inputs.

## Untrusted web input

The CLI preview accepts IPv4 loopback only. It validates Host, Origin, fetch metadata, content type and a single bounded Content-Length. The HTML response uses hashes for the packaged script and stylesheet. HTML interpolations are escaped. Markdown confines untrusted evidence to indented blocks. Responses request no storage. The Space uses a separate Gradio entrypoint and restricts its file, proxy and upload routes. Both entrypoints use the same audit handlers.

The built-in examples, uploads, snippets and `web --check` work offline. A public repository request accepts only a GitHub owner and project plus a separate validated ref. The fetcher constructs the codeload URL, checks the complete DNS response, dials an approved numeric address and verifies TLS for the original host. It rejects redirects and ignores proxy variables. Only public archives are cached, in memory, for at most 90 seconds, six entries or 32 MB. An upstream 403 or 429 pauses fresh requests for 60 seconds.

| Boundary | Application limits |
| --- | --- |
| Archives | 25,000,000 bytes per archive on the wire and expanded. Two uploaded archives share a 25,000,000-byte wire budget. Up to 1,500 entries and 250,000 Lean lines per archive. |
| Extraction | A fresh directory, allowlisted files and no nested extraction. Reject links, devices, traversal, sparse tar members, conflicting names and unsupported ZIP compression. |
| Input text | 64,000 bytes of Lean, 4,096 bytes of signature and 96,000 bytes of companion TeX. |
| Analysis | One serial analysis worker per server. A request has an 11.5-second budget, shared across both revisions. The parent terminates an overdue worker and owns temporary-file cleanup. Linux workers apply a 768 MiB address-space ceiling. |
| Output | 1,024 ledger rows per scan and an 8,000,000-byte response limit on audit POSTs. |

These controls apply to the server routes. Calling library functions directly bypasses worker isolation. Hosting providers can retain logs and request data. Use local inputs for sensitive work. Apply separate connection, memory and rate limits at any public deployment. The [offline regressions](../tests/test_web_and_security.py) exercise the implementation with local responses.

## Rollouts, mixed repositories and CI

Treat the frozen task, reward source and callbacks as trusted operator inputs. Do not let generated code choose its own theorem, allowed axioms or reference. Send oversized or malformed rollouts to a separate review path. The gate reads source without executing it. Verification of a candidate belongs in an independently isolated environment.

The bridge reads regular source files and rejects symlinked inputs. It caps each file at 4 MiB, 250,000 tokens and 256 delimiter levels, and each tree at 64 MiB of selected source. The automatic backend can change when a proposed revision adds a Dafny or Verus file. Pin `--backend lean` for required full Lean audits and check the expected file inventory separately. An unsupported language feature can leave a silent gap.

The [reusable workflow](../.github/workflows/speccone-audit.yml) requests read-only repository access. SARIF is uploaded as a workflow artifact. Review who can download it. Registration with code scanning would require a separate authorization decision.
