import json
from dataclasses import asdict
from pathlib import Path

import pytest
import yaml
from test_ledger import BODY, fixture_checker, target

from speccone import manifest_patch as patch
from speccone.canonical import digest, sha
from speccone.cli import main
from speccone.demo import demo
from speccone.replay_worker import check_payload


def test_data_only_replay_bundle(tmp_path, capsys):
    _, t = target()
    approved = tmp_path / "frozen.json"
    approved.write_text(json.dumps(asdict(t)))
    f = tmp_path / "proposal.json"
    bundle = dict(
        schema="speccone.replay/1", proof_body=BODY.decode(), target_sha256=digest(asdict(t))
    )
    f.write_text(json.dumps(bundle))
    assert main(["replay", str(f), "--target", str(approved)]) == 2
    assert json.loads(capsys.readouterr().out)["status"] == "not_checked"
    assert check_payload(approved, f, checker=fixture_checker).status == "verified"
    for mutation in (
        dict(target_sha256="a" * 64),
        dict(refute_name="Other"),
        dict(checker="project"),
    ):
        f.write_text(json.dumps(bundle | mutation))
        with pytest.raises(ValueError):
            check_payload(approved, f, checker=fixture_checker)


def test_manifest_append_preserves_bytes(monkeypatch, tmp_path):
    ledger = demo()["snapshots"]["v2_repaired"]
    f = tmp_path / "formalization.yaml"
    default = Path(__file__).resolve().parents[1] / ".work/v0.4.schema.json"
    schema = tmp_path / "schema.json"
    schema.write_bytes(b'{"type":"object","required":["review"]}')
    with pytest.raises(ValueError, match="pinned"):
        patch.patch_file(f, schema, ledger)
    if default.is_file():
        schema = default
    else:
        monkeypatch.setattr(patch, "SCHEMA_SHA256", sha(schema.read_bytes()))
    raw = b"""version: v0.4
# Preserve this comment exactly
project: {name: Test, authors: [Example], license: MIT}
sources: [{title: Example}]
automation: {methods: [{method: manual}]}
review: {status: unchecked, notes: text}
custom: {x: 1}"""
    f.write_bytes(raw)
    result = patch.patch_file(f, schema, ledger)
    assert result.startswith(raw) and f.read_bytes() == raw
    doc = yaml.safe_load(result)
    assert doc.pop("alignment")["speccone"]["snapshot_id"] == ledger["snapshot_id"]
    assert doc == yaml.safe_load(raw)
    for invalid in [
        result,
        raw.replace(b"v0.4", b"v0.3"),
        raw + b"\nreview: {}",
        b"version: v0.4\n",
    ]:
        f.write_bytes(invalid)
        with pytest.raises(ValueError):
            patch.patch_file(f, schema, ledger)
