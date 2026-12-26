"""Three-stage adversarial audit over a frozen theorem dossier."""

from __future__ import annotations

import re
from dataclasses import asdict, dataclass

from ..contracts import Contract
from .backends import Backend, Budget, Hosted, LocalCLI, Replay
from .probes import proposals
from .protocol import (
    DIMENSIONS,
    PROMPTS,
    SCHEMAS,
    TAXONOMY,
    VERSION,
    Invalid,
    canonical,
    decode,
    digest,
    generate_example,
    mask_lean,
    validate_lean,
)

__all__ = [
    "WitnessEngine",
    "Dossier",
    "Backend",
    "Budget",
    "Hosted",
    "Replay",
    "LocalCLI",
    "PROMPTS",
    "SCHEMAS",
    "VERSION",
    "TAXONOMY",
    "validate_lean",
    "generate_example",
    "Invalid",
    "digest",
    "add_provider_args",
    "provider",
]


@dataclass(frozen=True)
class Dossier:
    theorem: str
    latex: str
    cone: list[dict]  # id, code, path, line
    flags: list[dict]
    coverage: str = ""
    snapshot_id: str = ""
    contract: Contract | None = None

    def __post_init__(self):
        if not self.theorem.strip() or not self.latex.strip() or not self.cone:
            raise Invalid("missing target, claim or cone")
        if isinstance(self.contract, dict):
            object.__setattr__(self, "contract", Contract(**self.contract))
        if not self.snapshot_id:
            object.__setattr__(
                self, "snapshot_id", digest([self.theorem, self.latex, self.coverage, self.cone])
            )
        if self.contract is None:
            # Legacy proposal mode fixes the textual scope only. Generated examples
            # are always unbound and there is no promotion path to a receipt.
            object.__setattr__(
                self,
                "contract",
                Contract(
                    self.snapshot_id,
                    self.theorem,
                    self.theorem,
                    "scope",
                    "coverage",
                    self.latex,
                    "",
                    digest(self.cone),
                ),
            )
        c = self.contract
        if (
            c.snapshot_id != self.snapshot_id
            or c.root_name != self.theorem
            or not self.quoted(c.reference)
        ):
            raise Invalid("contract is not bound to this dossier")
        ids = set()
        for n in self.cone:
            if (
                not n["id"].strip()
                or n["id"] in ids
                or not n["code"].strip()
                or not n["path"].strip()
                or type(n["line"]) is not int
                or n["line"] < 1
            ):
                raise Invalid("invalid cone node")
            ids.add(n["id"])
        if not isinstance(self.flags, list) or not all(isinstance(f, dict) for f in self.flags):
            raise Invalid("expected a list of static flags")

    @classmethod
    def from_layer1(cls, raw, latex, coverage="", contract=None):
        """Normalize the Layer 1 --cone-out JSON without inferring a claim from its name."""
        nodes = [
            dict(
                id=d["name"],
                path=d["file"],
                line=d["line"],
                code=d["source"],
                context=d.get("context", []),
                opens=d.get("opens", []),
                origin=d["role"],
            )
            for d in raw["declarations"]
        ]
        if raw["root"] not in {n["id"] for n in nodes}:
            raise Invalid("missing root in Layer 1 cone")
        nodes.sort(key=lambda n: n["id"] != raw["root"])
        return cls(
            raw["root"],
            latex,
            nodes,
            raw["findings"],
            coverage,
            raw.get("snapshot_id") or "",
            contract,
        )

    def quoted(self, quote):
        return bool(quote.strip()) and (quote in self.latex or quote in self.coverage)


def _unique(rows):
    result = {r["id"]: r for r in rows}
    if len(result) != len(rows):
        raise Invalid("duplicate identifier")
    return result


def _align(d, a, nodes):
    obligations = _unique([x for k in DIMENSIONS for x in a[k]])
    if not obligations or not a["scope"]:
        raise Invalid("empty decomposition or no scope analysis")
    for clause in obligations.values():
        if not d.quoted(clause["claim_quote"]):
            raise Invalid("invented claim quote")
        node, quote = clause["node"], clause["lean_quote"]
        if clause["alignment"] == "missing":
            if node or quote:
                raise Invalid("missing clause must have empty location")
        elif node not in nodes or not quote.strip() or quote not in nodes[node]["code"]:
            raise Invalid("unknown definition or invented Lean quote")
    return obligations


def _attacks(b, obligations, nodes):
    attacks = _unique(b["attacks"])
    for w in attacks.values():
        if w["obligation"] not in obligations or w["node"] not in nodes:
            raise Invalid("dangling evidence")
        if not w["tags"] or len(set(w["tags"])) != len(w["tags"]):
            raise Invalid("expected unique P0 tags")
        symbol = w["symbol"]
        source = mask_lean(nodes[w["node"]]["code"])
        declared = re.findall(
            r"\b(?:def|abbrev|lemma|theorem|class|structure|inductive|opaque)\s+([\w.']+)", source
        )
        names = {n.rsplit(".", 1)[-1] for n in declared}
        if not re.fullmatch(r"[\w.']+", symbol) or symbol.rsplit(".", 1)[-1] not in names:
            raise Invalid("unknown target symbol")
        w["proof_body"] = w["proof"]
        code = generate_example(w.pop("prelude"), w.pop("goal"), w.pop("proof"), symbol)
        w.update(code=code, sha256=digest(code), status="syntax_only")
    return attacks


def _adjudicate(d, attacks, c):
    checks = c["checks"]
    if len(checks) != len(attacks) or {x["attack"] for x in checks} != attacks.keys():
        raise Invalid("defense must address each attack exactly once")
    sustained = []
    for check in checks:
        if check["outcome"] == "sustain":
            sustained.append(attacks[check["attack"]])
        if (check["outcome"] == "disclosed" or check["quote"]) and not d.quoted(check["quote"]):
            raise Invalid("defense cited a missing quote")
    verdict = c["verdict"]
    if verdict == "REVIEW" or any(x["outcome"] == "uncertain" for x in checks):
        return []
    if (verdict == "FAIL_P0") != bool(sustained):
        raise Invalid("verdict inconsistent with sustained witnesses")
    if verdict == "PASS_UNCONDITIONAL" and (
        c["disclosure_quote"] or any(x["outcome"] == "disclosed" for x in checks)
    ):
        raise Invalid("unconditional verdict conflicts with disclosure")
    if (verdict == "PASS_HONEST_PARTIAL" or c["disclosure_quote"]) and not d.quoted(
        c["disclosure_quote"]
    ):
        raise Invalid("partial verdict needs literal scope evidence")
    return sustained


class WitnessEngine:
    """Stage C is a fresh context with no flags or Stage B search commentary."""

    def __init__(self, backend: Backend, *, defense: Backend | None = None, budget=None):
        self.builder = backend
        self.defense = defense or backend
        self.budget = budget or Budget()

    def audit(self, dossier: Dossier):
        from copy import deepcopy

        d = deepcopy(dossier)
        contract = d.contract
        nodes = _unique(d.cone)
        source = asdict(d)
        source["contract_id"] = contract.id
        flags = source.pop("flags")
        a = self.budget.ask(self.builder, "A", dict(source, static_flags=flags))
        obligations = _align(d, a, nodes)
        data = dict(source, static_flags=flags, obligations=a, finite_probes=proposals(d.cone))
        if contract.kind != "scope":
            proposal = self.budget.ask(self.builder, "B_fixed", data)
            if obligations.get(proposal["obligation"], {}).get("claim_quote") != contract.reference:
                raise Invalid("candidate is not about the frozen clause")
            b = dict(
                attacks=[dict(proposal, id="frozen", prelude=[], goal=contract.expected_goal)],
                search_summary="Fixed directed goal",
            )
        else:
            b = self.budget.ask(self.builder, "B", data)
        attacks = _attacks(b, obligations, nodes)
        for w in attacks.values():
            w["contract_id"] = contract.id
            w["binding"] = "fixed_goal" if contract.kind != "scope" else "unbound_example"
        c = self.budget.ask(
            self.defense, "C", dict(source, obligations=a, attacks=list(attacks.values()))
        )
        witnesses = _adjudicate(d, attacks, c)
        tags = list(dict.fromkeys(t for w in witnesses for t in w["tags"]))
        return dict(
            version=VERSION,
            theorem=d.theorem,
            dossier_sha256=digest(asdict(d)),
            model_vote="REVIEW"
            if any(x["outcome"] == "uncertain" for x in c["checks"])
            else c["verdict"],
            outcome="REVIEW",
            receipt=None,
            contract_id=contract.id,
            snapshot_id=d.snapshot_id,
            direction=contract.direction,
            tags=tags,
            rationale=c["rationale"],
            alignment=a,
            search=b["search_summary"],
            attacks=list(attacks.values()),
            defense={k: v for k, v in c.items() if k != "verdict"},
            witnesses=witnesses,
            usage=self.budget.report(),
        )


def add_provider_args(parser):
    parser.add_argument("--provider", choices=["replay", "local", *Hosted.KEYS], default="replay")
    parser.add_argument("--tape", help="JSON object mapping request SHA-256 to response")
    parser.add_argument("--argv", help="JSON argv array for a trusted local model")
    parser.add_argument("--model", default="")
    parser.add_argument("--allow-network", action="store_true")
    parser.add_argument("--tokens", type=int, default=200000)
    parser.add_argument("--per-response", type=int, default=4096)
    parser.add_argument("--prices", nargs=2, type=float, metavar=("INPUT", "OUTPUT"))


def provider(args):
    from pathlib import Path

    if args.provider == "replay":
        if not args.tape:
            raise Invalid("offline mode needs --tape")
        return Replay(decode(Path(args.tape).read_text(encoding="utf-8")))
    if args.provider == "local":
        if not args.argv:
            raise Invalid("local mode needs --argv")
        return LocalCLI(decode(args.argv))
    return Hosted(args.provider, args.model, allow_network=args.allow_network)


def main():
    import argparse
    from pathlib import Path

    parser = argparse.ArgumentParser(description=__doc__)
    add_provider_args(parser)
    parser.add_argument("dossier", type=Path)
    parser.add_argument("--latex", type=Path, help="TeX statement for raw Layer 1 JSON")
    parser.add_argument("--coverage", type=Path, help="release scope for raw Layer 1 JSON")
    parser.add_argument("--contract", type=Path, help="auditor-supplied fixed target")
    args = parser.parse_args()
    raw = decode(args.dossier.read_text(encoding="utf-8"))
    d = (
        Dossier.from_layer1(
            raw,
            args.latex.read_text(encoding="utf-8"),
            args.coverage.read_text(encoding="utf-8") if args.coverage else "",
        )
        if args.latex
        else Dossier(**raw)
    )
    if args.contract:
        from dataclasses import replace

        d = replace(d, contract=Contract(**decode(args.contract.read_text(encoding="utf-8"))))
    engine = WitnessEngine(
        provider(args), budget=Budget(args.tokens, args.per_response, args.prices)
    )
    print(canonical(engine.audit(d)))


if __name__ == "__main__":
    main()
