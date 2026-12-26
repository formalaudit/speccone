# SpecCone field guide

Start with [the four proofs](../README.md) and [the rule reference](rules.md).
In v1.2.0, run `speccone pr-diff` to triage a change, `speccone prompt-pack` to inspect one theorem or `speccone mcp` to connect a local client.

| Question | Where to look |
| --- | --- |
| What did this PR introduce? | [PR review and reusable workflow](pr-diff.md) |
| How do I share one Lean theorem with an agent? | [MCP tools and audit packets](mcp.md) |
| Which argument determined the returned value? | [Return paths in kernel exports](export-flow.md) |
| Where did the 0/1,010 false-positive count come from? | [External Mathlib projects](mathlib.md) |
| Which input supplied this proof? | [Assumption Ledger and proof evidence](evidence.md) |
| Can I run a scan on an unfamiliar repository? | [Trust boundaries](threat-model.md) |
| How do I score a Lean completion? | [RLVR callbacks](rlvr.md) |
| Which contract changed? | [Dafny and Verus](software-bridge.md) |
| Which inputs were held out? | [Datasets](dataset.md) and [measured comparisons](comparisons.md) |
| How do I run the demo locally? | [Web preview](../hf_space/README.md) |

[A worked example](discoverability.md) shows why searching for a theorem name can miss the proof.

## Follow a named Lean theorem

Run the relevant command with your own project, declaration and evidence files.

```sh
speccone scan project --backend lean --root Project.result --tex paper.tex --export proof.ndjson.gz --cone-out dossiers
speccone trace proof.ndjson.gz Project.result --repo project --explain-edges
speccone diff old/ new/ --old-export old.ndjson.gz --new-export new.ndjson.gz
speccone scope project --root Project.result --tex claim.tex --coverage coverage.md
speccone preflight project --root Project.result --receipt capture.json
```

A scan reads a directory, Lean file or tar archive as data. A [mapping](../speccone/snapshots/v1_smuggled_fail/speccone.json) links quoted clauses to roots. `diff` discovers `speccone.json` and `paper/main.tex` in each directory. Supply these explicitly to `scan`. Lean also supports `md`, `palomar` and `formalization.yaml` output. The [evidence guide](evidence.md) covers review, replay receipts, shared witnesses, finite strategies and limitations.

The [reader](../speccone/export_ir.py) accepts lean4export 3.1.0 NDJSON, plain or gzip. The wheel ships [C++17 source](../speccone/native/ir_walk.cpp). For PyPI 1.2.0, `speccone build-native` requires a C++17 compiler, simdjson, zlib and CommonCrypto on macOS or OpenSSL on Linux; source at [`b0ed8bc`](https://github.com/formalaudit/speccone/blob/b0ed8bc76c8ff743cd241d8195ecd17b2f29642b/speccone/native/__init__.py#L38) and later needs only a C++17 compiler and zlib. The reader uses a matching cached binary when present and falls back to Python when absent. Set `SPECCONE_IR_BACKEND=python` to force Python. The separate [Lean companion](../lean_meta/SpecConeMeta.lean) is included in the source distribution.

The source reader tracks explicit section inputs, renamed declarations and module visibility. A direct `s.val.field` can yield a `source_guess`. When a returned function crosses an unresolved import boundary, or a function or structure passes through an unresolved equality transport, inspect [the return classification](export-flow.md) and both `return_unknown` and `unknown` before drawing conclusions.

## Follow a typeclass across files

From the checkout, compare two source scans.

```sh
speccone scan tests/fixtures/typeclasses/adversarial --root forwarded
speccone scan tests/fixtures/typeclasses/clean --root checked
```

Both proofs return a field of a class parameter. For `forwarded`, the scanner finds no independent instance and flags the input (S1) and projection (S2). For `checked`, it finds `boundAt` in the imported `Proofs.lean`. Inspect [`local_instances`](evidence.md#local-typeclasses) to see which candidates were in scope.

## Export a trusted Lake project

**Lake can execute project code.** From a trusted project root with the matching Lean 4.36 toolchain active, replace `Project.result` with your theorem.

```sh
speccone scan . --backend lean --root Project.result --export auto \
  --lean4export-bin "$(lean --print-prefix)/bin/leanexport" --strict-export
```

Repeat `--root` for more theorems. Without an explicit binary, SpecCone looks for `lean4export` on `PATH`. It builds the selected modules in a registered Lake project and caches the export. Use `--export-cache DIR` to select a private cache and `--export-timeout SECS` to change the 120-second deadline.

With `--strict-export`, an export failure exits 2. Omit it to keep a source report on failure. Check [`auto_export_status`](evidence.md#automatic-export) before relying on proof terms. For unfamiliar projects, leave off `--export auto` and [keep the scan static](threat-model.md#automatic-export).

## Review with pre-commit

With SpecCone installed, run `python -I -B -m speccone.review_hook` at the project root. The [hook](../speccone/review_hook.py) scans the whole working tree, prints up to six locations and exits 0 even for findings. Scan or report failures return 2. Check diagnostics and coverage separately.

The [hook manifest](../.pre-commit-hooks.yaml) exposes `speccone-review` to consumers that pin a reviewed Git checkout. For a local wheel, put this entry in the subject's `.pre-commit-config.yaml` and keep that environment active.

```yaml
repos:
  - repo: local
    hooks:
      - id: speccone-review
        name: SpecCone source review
        entry: python -I -B -m speccone.review_hook
        language: system
        files: '(?i)(\.(lean|dfy|rs|tex)$|(^|/)speccone\.json$)'
        pass_filenames: false
        verbose: true
```

Try `pre-commit run speccone-review --all-files` before enabling it with `pre-commit install`. Large projects may prefer CI.

### Preview a read-only workflow

Run `python3 examples/render_ci.py` to inspect the bundled workflow's pinned steps. To render a caller, give [the example](../examples/render_ci.py) a local auditor checkout and its reviewed 40-character commit. It reads local Git objects and writes YAML to standard output. Verify the repository identity and commit before using the output.

The [reusable workflow](../.github/workflows/speccone-audit.yml) separates the auditor from the subject, requests only `contents: read` and attaches SARIF as a downloadable artifact. It does not comment on pull requests or write to code scanning. The [Lean action](../ci/action/action.yml) also accepts a previous checkout as a baseline.
