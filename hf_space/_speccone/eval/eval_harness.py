"""Run a panel and score it against a separate label file. JSON in, JSON out."""

from __future__ import annotations

import argparse
import base64
import hashlib
from pathlib import Path

from speccone.neurosymbolic.protocol import VERSION, Invalid, canonical, decode, digest
from speccone.neurosymbolic.witness_engine import Budget, add_provider_args, provider
from speccone.parser import EXCLUDED, excluded_path, read_sources

from .baselines import SYSTEMS, Claim, Repository, run
from .curves import render_curves
from .metrics import aggregate, bootstrap, pareto


def _read(path):
    if excluded_path(path):
        raise Invalid("excluded input")
    return path.read_text(encoding="utf-8")


def archived_kernel(root, sources, module):
    """Decode the source_digest + 4k_replay_report layout. Reject unbound evidence."""
    r = decode(_read(root / "4k_replay_report.json"))
    if not module.isidentifier() or EXCLUDED.search(module):
        raise Invalid("invalid root module")
    ordered = ["lakefile.toml", "lean-toolchain", module + ".lean"]
    if (root / "lake-manifest.json").is_file():
        ordered.append("lake-manifest.json")
    ordered += sorted(p for p in sources if p.startswith(module + "/"))
    if set(sources) != {p for p in ordered if p.endswith(".lean")}:
        raise Invalid("unbound Lean sources")
    sha = hashlib.sha256()
    for name in ordered:
        p = root / name
        if (
            excluded_path(p)
            or EXCLUDED.search(name)
            or not p.resolve().is_relative_to(root.resolve())
        ):
            raise Invalid("excluded input")
        raw = p.read_bytes()
        if name in sources and sources[name] != raw.decode("utf-8-sig").replace("\r\n", "\n"):
            raise Invalid("source changed")
        sha.update(name.encode() + b"\0" + hashlib.sha256(raw).digest())
    if sha.hexdigest() != r["source_sha256"] or r["build_ran"] is not True:
        raise Invalid("build receipt mismatch")
    from speccone.receipts import names, nano_count

    targets = names(r["targets"], nonempty=True)
    if targets != set(r["axioms"]) or not targets.issubset(r["export"]["targets"]):
        raise Invalid("incomplete axiom inventory")
    axioms = set(r["export"]["axioms"]).union(*r["axioms"].values())
    codes = r["replay_exit_codes"]
    if any(type(codes[k]) is not int for k in ("nanoda_bin", "leanchecker_from_export")):
        raise Invalid("missing checker exit status")
    if codes["nanoda_bin"] == 0:
        nano_count(r["nanoda_bin"])
    return dict(
        snapshot=digest(sources),
        targets=sorted(targets),
        export_sha256=r["export"]["sha256"],
        lean_exit=codes["leanchecker_from_export"],
        nanoda_exit=codes["nanoda_bin"],
        sorry_count=int("sorryAx" in axioms),
        custom_axioms=len(axioms - {"propext", "Classical.choice", "Quot.sound", "sorryAx"}),
        seconds=None,
        receipt_sha256=digest(r),
    )


def load_manifest(path):
    items = decode(_read(path))
    repos = []
    for row in items:
        if "root" in row:
            root = path.parent / row["root"]
            sources = read_sources(root)
            tex = _read(root / row.get("tex", "main.tex"))
            kernel = (
                archived_kernel(root, sources, row["replay_module"])
                if row.get("replay_module")
                else row.get("kernel")
            )
        else:
            sources, tex, kernel = row["sources"], row["tex"], row.get("kernel")
        claims = [Claim(**c) for c in row["claims"]]
        repos.append(Repository(row["id"], row["family"], sources, tex, claims, kernel))
    if not repos or len({r.id for r in repos}) != len(repos):
        raise Invalid("empty or duplicate repository id")
    return repos


def evaluate(
    repos,
    methods=SYSTEMS,
    *,
    backend=None,
    defense=None,
    tokens=200000,
    per_response=4096,
    prices=None,
):
    if not methods or len(set(methods)) != len(methods):
        raise Invalid("select distinct methods")
    panel = {method: [] for method in methods}
    for repo in repos:
        for method in methods:
            result = run(
                method,
                repo,
                backend=backend,
                defense=defense,
                budget=Budget(tokens, per_response, prices),
            )
            panel[method].append(result)
    return panel


def score(panel, labels, *, receipts=None, samples=2000, seed=2641):
    summary = {k: aggregate(runs, labels, receipts) for k, runs in panel.items()}
    ci = bootstrap(panel, labels, samples=samples, seed=seed, receipts=receipts)
    return dict(
        table1=summary,
        bootstrap=ci,
        pareto_f1=pareto(summary),
        pareto_accuracy=pareto(summary, "accuracy"),
    )


def load_labels(path, repos):
    """Join only the requested, revision-bound obligations from a public benchmark."""
    raw = _read(path)
    if path.suffix != ".jsonl":
        return decode(raw)
    rows = {}
    for line in raw.splitlines():
        if not line.strip():
            continue
        row = decode(line)
        if row["id"] in rows:
            raise Invalid("duplicate benchmark record")
        rows[row["id"]] = row
    labels, seen = {}, set()
    for repo in repos:
        labels[repo.id] = {}
        revisions, verdicts = set(), set()
        source_hashes = {
            name: base64.b64encode(hashlib.sha256(body.encode()).digest()).decode()
            for name, body in repo.sources.items()
        }
        inventory = set(source_hashes.values())
        tex_hash = digest(repo.tex)
        for claim in repo.claims:
            if claim.id not in rows or claim.id in seen:
                raise Invalid("unmatched or reused benchmark id")
            row = rows[claim.id]
            seen.add(claim.id)
            revisions.add(row["lean_content_sha256"])
            verdicts.add(row["verdict"])
            entry_hash = source_hashes[claim.entry]
            if (
                repo.family != row["paper_family"]
                or claim.theorem.rsplit(".", 1)[-1] != row["lean_theorem_name"].rsplit(".", 1)[-1]
                or tex_hash != row["latex_source_ref"]["sha256"]
                or any(f["sha256_base64"] not in inventory for f in row["lean_files"])
                or row["severity"] not in ("P0", "P1", "P2", "NONE")
                or not any(
                    f["role"] == "theorem" and f["sha256_base64"] == entry_hash
                    for f in row["lean_files"]
                )
            ):
                raise Invalid("revision or target mismatch for " + claim.id)
            labels[repo.id][claim.id] = (
                [row["taxonomy_primary"], *row["taxonomy_secondary"]]
                if row["severity"] == "P0"
                else []
            )
        expected = "FAIL_P0" if any(labels[repo.id].values()) else "PASS_0P0"
        if len(revisions) != 1 or verdicts != {expected}:
            raise Invalid("mixed source versions or incomplete P0 labels")
    return labels


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("manifest", type=Path)
    p.add_argument("--labels", type=Path)
    p.add_argument("--curves", type=Path, help="optional cost–accuracy SVG")
    p.add_argument("--freeze", type=Path, help="independently curated split/contract manifest")
    p.add_argument("--methods", nargs="+", choices=SYSTEMS, default=SYSTEMS)
    p.add_argument("--samples", type=int, default=2000)
    p.add_argument("--seed", type=int, default=2641)
    add_provider_args(p)
    args = p.parse_args()
    if args.curves and not args.labels:
        p.error("--curves requires --labels")
    model = provider(args) if set(args.methods) & {SYSTEMS[i] for i in (2, 3, 5)} else None
    repos = load_manifest(args.manifest)
    freeze_id = None
    if args.freeze:
        from .freeze import freeze

        rows = decode(_read(args.freeze))
        freeze_id = freeze(rows)
        expected = {
            (r.id, c.id, r.family, r.snapshot, digest(vars(c))) for r in repos for c in r.claims
        }
        actual = {
            (x["repo"], x["claim_id"], x["family"], x["snapshot_id"], x["contract_id"])
            for x in rows
        }
        if expected != actual:
            raise Invalid("frozen manifest mismatch")
    panel = evaluate(
        repos,
        args.methods,
        backend=model,
        tokens=args.tokens,
        per_response=args.per_response,
        prices=args.prices,
    )
    out = dict(
        version=VERSION,
        panel=panel,
        freeze_id=freeze_id,
        rates=args.prices,
        tokens=args.tokens,
        synthetic=any((repo.kernel or {}).get("fixture_only") for repo in repos),
        mode=args.provider if model else "deterministic",
    )
    if args.labels:
        receipts = {}
        out.update(
            score(
                panel,
                load_labels(args.labels, repos),
                receipts=receipts,
                samples=args.samples,
                seed=args.seed,
            )
        )
        if args.curves:
            title = (
                "Offline replay · engineering check only"
                if out["synthetic"] or (model and args.provider == "replay")
                else "SpecCone"
            )
            args.curves.write_text(
                render_curves(out["table1"], title=title, score="accuracy"), encoding="utf-8"
            )
    print(canonical(out))


if __name__ == "__main__":
    main()
