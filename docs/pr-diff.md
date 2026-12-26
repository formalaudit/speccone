# Review a Lean pull request

From a checkout of SpecCone, try the bundled revisions.

```sh
speccone pr-diff speccone/snapshots/v1_smuggled_fail \
  speccone/snapshots/v3_honest_conditional --targets nextBound
```

The proof still uses `StepBound.upper`. The new finding points to `Claim.md:1` because the claim now discloses the assumption. Comparing the first revision to the repaired second revision produces no new finding.

## Choose the output

```sh
speccone pr-diff base/ head/ --max-findings 3
speccone pr-diff base/ head/ --targets A.result B.result --format json
speccone pr-diff base/ head/ --fail-on-new-p0
```

Both paths are read as data. No Git history, network access or Lake build is needed. Like `diff`, the command discovers `speccone.json` and `paper/main.tex`. A [mapping](evidence.md#anchors) supplies the declared claim scope. Give fully qualified theorem names to include targets outside the default roots and restrict the review to those targets.

The report compares evidence for each affected theorem. An existing warning survives a line move without reappearing in the review. A new caller of an old axiom can create a new trust block. Missing local instances, added hypotheses, unlinked constructors and narrower disclosures can also appear. Multiple warnings about a single input share one entry. A proof hash change alone produces no entry. Use `speccone diff base/ head/ --json` for the full comparison.

**P0** is a review priority. It covers new S0 errors, trust blocks and forwarding an unlocated input under a claim marked `full`. The default exit code is 0. With `--fail-on-new-p0` any new P0 gives exit code 1. Input errors exit 2. The limit affects display only, including when it is zero. JSON reports `total`, `new_p0`, `omitted` and `findings`. Each item has a head location, root, claim, dependency, summary and `unknown_reasons`.

## GitHub Actions

Save this caller as `.github/workflows/speccone-pr-diff.yml` in the project under review. For a fixed audit policy, replace the tag with a reviewed commit SHA.

```yaml
name: Lean changes
"on": pull_request
permissions:
  contents: read
jobs:
  review:
    uses: formalaudit/speccone/.github/workflows/speccone-pr-diff.yml@v1.2.0
    with:
      max-findings: 3
      fail-on-new-p0: false
```

The [reusable workflow](../.github/workflows/speccone-pr-diff.yml) checks out the auditor, base and head separately. It writes Markdown to the job summary, with links to the head commit. It needs no PR write permission. For an interactive follow-up, use [`speccone_diff` over MCP](mcp.md).
