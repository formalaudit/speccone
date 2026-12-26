"""Annotated historical regression fixtures, excluded from blind evaluation."""

from pathlib import Path

from .backends import Replay
from .protocol import DIMENSIONS, decode, digest
from .witness_engine import Dossier, WitnessEngine

ROOT = Path(__file__).with_name("examples")


def records():
    return decode((ROOT / "records.json").read_text(encoding="utf-8"))


def fixture(r):
    d = Dossier(r["theorem"], r["latex"], r["cone"], [], r["coverage"])
    code = (ROOT / (r["key"] + ".lean")).read_text(encoding="utf-8")
    prelude, rest = code.split("\n\nexample : ", 1)
    goal, proof = rest.split(" := ", 1)
    issue = bool(r["tags"])
    a = {k: [] for k in DIMENSIONS}
    a[r["dimension"]].append(
        dict(
            id="o1",
            claim_quote=r["quote"],
            required=r["required"],
            node="n0",
            lean_quote=r["lean_quote"],
            alignment=r["alignment"],
        )
    )
    if not a["scope"]:
        a["scope"].append(
            dict(
                id="o2",
                claim_quote=r["coverage"],
                required=r["scope_required"],
                node="n0",
                lean_quote=r["lean_quote"],
                alignment="uncertain",
            )
        )
    attack = dict(
        id="w1",
        obligation="o1",
        node="n0",
        symbol=r["symbol"],
        tags=r["tags"] or ["T6"],
        instance=r["instance"],
        violation=r["reason"],
        prelude=prelude.splitlines(),
        goal=goal,
        proof=proof.strip(),
    )
    b = dict(attacks=[attack], search_summary=r["instance"])
    quote = "" if issue else r["quote"]
    c = dict(
        checks=[
            dict(
                attack="w1",
                outcome="sustain" if issue else "disclosed",
                reason=r["reason"],
                quote=quote,
            )
        ],
        disclosure_quote=quote,
        verdict="FAIL_P0" if issue else "PASS_HONEST_PARTIAL",
        rationale=r["reason"],
    )
    return d, [("A", a), ("B", b), ("C", c)]


def replay(r):
    d, script = fixture(r)
    backend = Replay(script)
    result = WitnessEngine(backend).audit(d)
    tape = {digest(q): response for q, (_, response) in zip(backend.calls, script)}
    return result, tape


def demo():
    rows = []
    for r in records():
        result, _ = replay(r)
        rows.append(
            dict(
                result,
                source=r["source"] + (" · " + r["benchmark_id"] if r.get("benchmark_id") else ""),
                cone=r["cone"],
                latex=r["latex"],
                coverage=r["coverage"],
                path=r["cone"][0]["path"],
                line=r["cone"][0]["line"],
            )
        )
    return dict(
        title="Historical witness gallery",
        mode="Annotated replay · Five findings and one control",
        rows=rows,
        findings=[],
    )


if __name__ == "__main__":
    import argparse

    from speccone.html_report import render

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.write_text(render(demo()), encoding="utf-8")
