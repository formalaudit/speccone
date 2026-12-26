"""Comparable single-repository runners. No labels or audit narratives enter this module."""

from __future__ import annotations

import re
import subprocess
import time
from dataclasses import dataclass

from speccone.layer1 import Project, Static, tag
from speccone.neurosymbolic.witness_engine import Budget, Invalid, WitnessEngine, digest

from . import junk

SYSTEMS = (
    "B0_KernelOnly",
    "B1_JunkValueLinter",
    "B2_NaiveLLMJudge",
    "B3_SingleStmtDrift",
    "M1_SpecConeStatic",
    "M2_SpecConeFull",
)


@dataclass(frozen=True)
class Claim:
    id: str
    theorem: str
    latex: str
    entry: str
    coverage: str = ""
    contract: dict | None = None


@dataclass
class Repository:
    id: str
    family: str
    sources: dict[str, str]
    tex: str
    claims: list[Claim]
    kernel: dict | None = None

    def __post_init__(self):
        if (
            not self.id
            or not self.family
            or not self.claims
            or not self.tex.strip()
            or not self.sources
            or len({c.id for c in self.claims}) != len(self.claims)
        ):
            raise Invalid("empty repository or duplicate claim")
        for c in self.claims:
            if not c.id or not c.theorem or not c.latex.strip() or not self.sources.get(c.entry):
                raise Invalid("missing theorem, entry module or LaTeX")
        self.snapshot = digest(self.sources)
        self.loc = sum(len(s.splitlines()) for s in self.sources.values())


def _predict(tags, evidence):
    return dict(
        verdict="FAIL_P0" if tags else "PASS_UNCONDITIONAL",
        tags=list(dict.fromkeys(tags)),
        evidence=evidence,
    )


def kernel_only(repo):
    """Consume independently acquired, snapshot-bound Lean and nanoda_bin receipts."""
    k = repo.kernel
    if (
        not k
        or k.get("snapshot") != repo.snapshot
        or any(
            type(k.get(key)) is not int or k[key] < 0
            for key in ("lean_exit", "nanoda_exit", "sorry_count", "custom_axioms")
        )
        or not re.fullmatch("[a-f0-9]{64}", k.get("export_sha256", ""))
        or not set(c.theorem for c in repo.claims).issubset(k.get("targets", []))
    ):
        raise Invalid("missing, incomplete or mismatched kernel receipt")
    rejected = any(k[key] for key in ("lean_exit", "nanoda_exit", "sorry_count", "custom_axioms"))
    # A build rejection is a repository alarm. Never fabricate theorem diagnoses.
    preds = {}
    for c in repo.claims:
        alarm = rejected and c.theorem in k.get("failed_targets", [])
        preds[c.id] = dict(
            verdict="FAIL_P0" if alarm else "PASS_UNCONDITIONAL",
            tags=[],
            evidence="kernel rejection" if alarm else "no localized kernel alarm",
        )
    return rejected, preds


def judge(budget, backend, method, repo, claim, project):
    if method == SYSTEMS[2]:
        # Explicit allowlist. Do not send the corpus id, file tree, role labels, receipts or cone.
        data = dict(
            target=claim.theorem,
            latex=claim.latex,
            coverage=claim.coverage,
            main_tex=repo.tex,
            entry_module=repo.sources[claim.entry],
        )
        stage = "B2"
    else:
        decl = project.decls[claim.theorem]
        data = dict(
            latex=claim.latex,
            coverage=claim.coverage,
            signature=(
                project.section_context(decl) + "\ntheorem " + claim.theorem + " " + decl.signature
            ).strip(),
        )
        stage = "B3"
    answer = budget.ask(backend, stage, data)
    tags = answer["tags"]
    if bool(tags) != (answer["verdict"] == "FAIL_P0") or len(set(tags)) != len(tags):
        raise Invalid("inconsistent or unresolved " + stage + " response")
    return answer


def run(method, repo, *, backend=None, defense=None, budget=None):
    """Inputs are loaded once outside timing. Include parsing and all provider calls."""
    if method not in SYSTEMS:
        raise Invalid("unknown method")
    budget = budget or Budget()
    if budget.calls:
        raise Invalid("use a fresh budget for each repository and method")
    use_model = method in (SYSTEMS[2], SYSTEMS[3], SYSTEMS[5])
    if use_model and backend is None:
        raise Invalid("model backend required")
    predictions = {}
    start = time.perf_counter()
    rejected = False
    if method == SYSTEMS[0]:
        try:
            rejected, predictions = kernel_only(repo)
        except Invalid as exc:
            predictions = {
                c.id: dict(verdict="REVIEW", tags=[], error=str(exc)) for c in repo.claims
            }
    else:
        project = None
        if method == SYSTEMS[1]:
            project = Project(repo.sources)
        if method == SYSTEMS[3]:
            project = Project({c.entry: repo.sources[c.entry] for c in repo.claims})
        if method in SYSTEMS[4:]:
            # A missing declaration must not remove every other target from the panel.
            checked = Project(repo.sources)
            names = [
                c.theorem
                for c in repo.claims
                if c.theorem in checked.decls and checked.decls[c.theorem].theorem
            ]
            static = Static(repo.sources, names) if names else None
            project = static.project if static else checked
        for c in repo.claims:
            try:
                if project is not None:
                    decl = project.decls.get(c.theorem)
                    if not decl or not decl.theorem or decl.file != c.entry:
                        raise Invalid("target not found at entry module: " + c.theorem)
                if method == SYSTEMS[1]:
                    hits = junk.run(project, c.theorem)
                    answer = _predict(["T7"] if hits else [], hits)
                elif method in SYSTEMS[2:4]:
                    answer = judge(budget, backend, method, repo, c, project)
                elif method == SYSTEMS[4]:
                    flags = static.signals(c.theorem)
                    answer = _predict([tag(f) for f in flags], flags)
                else:
                    engine = WitnessEngine(backend, budget=budget, defense=defense)
                    from dataclasses import replace

                    d = static.dossier(c.theorem, c.latex, c.coverage)
                    d = replace(
                        d,
                        snapshot_id=digest([repo.snapshot, repo.tex, c.coverage]),
                        contract=c.contract,
                    )
                    answer = engine.audit(d)
                    answer.pop("usage")
            except (
                ValueError,
                KeyError,
                TypeError,
                RuntimeError,
                OSError,
                subprocess.SubprocessError,
            ) as exc:
                answer = dict(verdict="REVIEW", tags=[], error=type(exc).__name__ + ": " + str(exc))
            if use_model:
                if "verdict" in answer:
                    answer["model_vote"] = answer.pop("verdict")
                answer.update(outcome="REVIEW", receipt=None)
            predictions[c.id] = answer
    seconds = time.perf_counter() - start
    if method == SYSTEMS[0]:
        # Do not price a JSON lookup as a build.
        seconds = (repo.kernel or {}).get("seconds")
    usage = budget.report()
    if not use_model:
        usage["usd"] = 0.0
    return dict(
        repo=repo.id,
        family=repo.family,
        method=method,
        snapshot=repo.snapshot,
        backend=backend.name if use_model else None,
        seconds=seconds,
        usage=usage,
        targets={c.id: c.theorem for c in repo.claims},
        claim_hashes={c.id: digest(vars(c)) for c in repo.claims},
        kernel_rejected=rejected,
        loc=repo.loc,
        predictions=predictions,
    )
