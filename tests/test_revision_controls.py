import json

import pytest

from speccone.canonical import digest
from speccone.cli import main
from speccone.eval.paired_review import DECISIONS, score_pairs


def panel():
    items = []
    predictions = []
    labels = []
    budget = dict(minutes_per_item=10)
    for i, (actual, guess) in enumerate([(0, 0), (1, 0), (2, 2), (1, None), (3, 3)]):
        item = dict(
            id=str(i),
            clause="A",
            direction="coverage",
            kind="synthetic",
            authorized=True,
            split="holdout",
            family=str(i),
            lineage=str(i),
            provenance="simulated",
            allowed_inputs=[],
            policy_version="example",
            source_available=True,
            proof_available=True,
            before=digest([i, 0]),
            after=digest([i, 1]),
        )
        items.append(item)
        pin = dict(id=str(i), input_sha256=digest(item))
        labels.append(dict(**pin, decision=DECISIONS[actual]))
        predictions.append(
            dict(
                **pin,
                decision=DECISIONS[guess] if guess is not None else "UNKNOWN",
                review_minutes=i + 1,
            )
        )
    manifest = dict(
        schema="speccone.pairs/1",
        items=items,
        labels_sha256=digest(labels),
        budget_sha256=digest(budget),
    )
    return manifest, labels, predictions, budget


def test_matched_panel(tmp_path, capsys):
    files = []
    for i, data in enumerate(panel()):
        path = tmp_path / f"{i}.json"
        path.write_text(json.dumps(data))
        files.append(str(path))
    assert (
        main(
            [
                "eval",
                "pairs",
                files[0],
                "--labels",
                files[1],
                "--predictions",
                files[2],
                "--budget",
                files[3],
            ]
        )
        == 0
    )
    row = json.loads(capsys.readouterr().out)["results"]["synthetic"]
    assert row["minutes_per_correct_review"] == 5 and row["abstention_rate"] == 0.2
    assert row["false_repair_rate"] == 0.25 and row["macro_f1"] == pytest.approx(2 / 3)
    assert row["by_decision"][DECISIONS[0]]["precision"] == 0.5
    assert row["by_decision"][DECISIONS[0]]["recall"] == 1
    assert row["by_decision"][DECISIONS[1]]["precision"] is None and row["undefined"]


@pytest.mark.parametrize(
    "case", ["swap", "repeated", "unbound", "over_budget", "family", "lineage", "after"]
)
def test_panel_rejections(case):
    m, labels, p, b = panel()
    if case == "swap":
        labels[0]["decision"], labels[1]["decision"] = labels[1]["decision"], labels[0]["decision"]
    elif case == "repeated":
        p.append(p[1])
    elif case == "unbound":
        p[0]["input_sha256"] = p[1]["input_sha256"]
    elif case == "over_budget":
        p[0]["review_minutes"] = 11
    else:
        row = m["items"][-1]
        row.update(split="train", **{case: m["items"][0][case]})
        labels[-1]["input_sha256"] = digest(row)
        m["labels_sha256"] = digest(labels)
        p.pop()
    with pytest.raises(ValueError):
        score_pairs(m, labels, p, b, "holdout")
