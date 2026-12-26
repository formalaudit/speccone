import pytest

from speccone.receipts import SAFEVERIFY, ingest_receipt

COMMIT = "a" * 40
NAME = "Example.target"


def capture(tool="SafeVerify"):
    info = dict(constInfo=dict(kind="theorem"), axioms=["propext"])
    row = [
        NAME,
        dict(targetInfo=dict(info, axioms=["sorryAx"]), solutionInfo=info, failureMode=None),
    ]
    versions = {"SafeVerify": SAFEVERIFY, "Palomar": "1", "nanoda_bin": "checked-count/1"}
    reports = {
        "SafeVerify": [row],
        "Palomar": dict(
            schema_version=1,
            status="pass",
            stage="complete",
            errors=[],
            source=dict(commit=COMMIT),
            comparator=dict(theorem_names=[NAME], permitted_axioms=["propext"]),
            kernels=[dict(name="con-ron")],
            kernel_attempts=[dict(name="con-ron", status="accepted")],
        ),
        "nanoda_bin": dict(
            targets=[NAME],
            declarations=31580,
            nanoda_bin="Checked 31580 declarations with no errors",
            axioms={NAME: ["propext"]},
            export_axioms=["propext"],
        ),
    }
    return dict(
        schema="speccone.check/1",
        snapshot_id="f" * 64,
        tool=tool,
        version=versions[tool],
        report=reports[tool],
        exit_code=0,
        global_axiom_violations=[],
    )


def inspect(value):
    return ingest_receipt(value, snapshot_id="f" * 64, targets=[NAME], commit=COMMIT)


@pytest.mark.parametrize("tool", ["SafeVerify", "Palomar", "nanoda_bin"])
def test_observation_never_grants_trust(tool):
    value = capture(tool)
    assert inspect(value)["status"] == "observed_pass"
    assert inspect(value)["artifact_trust"] == "NOT_CHECKED"
    for patch in (
        dict(exit_code=1),
        dict(exit_code=False),
        dict(global_axiom_violations=["bad"]),
        dict(timed_out=True),
        dict(snapshot_id="old"),
        dict(schema="unknown"),
        dict(version="next"),
        dict(import_only=True),
        dict(report=[]),
        dict(report=None),
    ):
        assert inspect(value | patch)["status"] != "observed_pass"
    for key in value:
        assert inspect({k: v for k, v in value.items() if k != key})["status"] != "observed_pass"


@pytest.mark.parametrize("failure", ["notFound", "thmType", {"kind": ["ctor", "thm"]}, "axioms"])
def test_failure_mode(failure):
    value = capture()
    value["report"][0][1]["failureMode"] = failure
    assert inspect(value)["status"] == "rejected"


def test_safeverify_contract():
    v = capture()
    assert inspect(dict(v, report=v["report"] * 2))["status"] == "not_checked"
    assert inspect(dict(v, report=[dict(passed=True)]))["status"] == "not_checked"
    assert inspect(dict(v, exit_code=1, report=[]))["status"] == "rejected"
    v["report"][0][1]["solutionInfo"]["axioms"] = ["sorryAx"]
    assert inspect(v)["status"] == "rejected"
    v["report"][0][1]["solutionInfo"] = None
    assert inspect(v)["status"] == "not_checked"


def test_stale_and_partial():
    p = capture("Palomar")
    for patch in (
        dict(source=dict(commit="b" * 40)),
        dict(status="pending"),
        dict(stage="preparation"),
        dict(kernels=[]),
        dict(errors=["failed"]),
        dict(kernel_attempts=[dict(name="con-ron", status="rejected")]),
    ):
        assert inspect(dict(p, report=p["report"] | patch))["status"] != "observed_pass"
    n = capture("nanoda_bin")
    for patch in (
        dict(axioms={}),
        dict(export_axioms=["bad"]),
        dict(declarations=1),
        dict(nanoda_bin="error: Checked 31580 declarations with no errors"),
    ):
        assert inspect(dict(n, report=n["report"] | patch))["status"] != "observed_pass"


def test_archived_nanoda_stream_binding():
    export = {"stream_sha256": "a" * 64, "declarations": 31580}
    value = dict(capture("nanoda_bin"), version="4k/1")
    raw = value["report"]
    raw["export"] = dict(sha256=export["stream_sha256"], targets=[NAME], axioms=["propext"])
    del raw["export_axioms"], raw["declarations"]

    def check(pinned):
        return ingest_receipt(
            value, snapshot_id=value["snapshot_id"], targets=[NAME], export=pinned
        )["status"]

    assert check(export) == "observed_pass"
    for other in [None, {}, dict(export, declarations=1), dict(export, stream_sha256="0" * 64)]:
        assert check(other) == "not_checked"
    raw["export"]["sha256"] = None
    assert check(dict(export, stream_sha256=None)) == "not_checked"
    raw["export"]["sha256"] = export["stream_sha256"]
    raw["replay_exit_codes"] = dict(nanoda_bin=1)
    assert check(export) == "rejected"


def test_preflight_cli(tmp_path, capsys):
    import json

    from speccone.checks import scan
    from speccone.cli import main

    src = tmp_path / "Main.lean"
    src.write_text("namespace Example\ntheorem target : True := trivial\nend Example\n")
    path = tmp_path / "receipt.json"
    v = capture()
    v["snapshot_id"] = scan(tmp_path)["ledger"]["snapshot_id"]
    for exit_code, expected in [(0, 0), (1, 1), (False, 2)]:
        path.write_text(json.dumps(dict(v, exit_code=exit_code)))
        assert (
            main(["preflight", str(tmp_path), "--receipt", str(path), "--root", NAME]) == expected
        )
        report = json.loads(capsys.readouterr().out)
        assert report["artifact_trust"] == "NOT_CHECKED"
    path.write_text(json.dumps(v))
    src.write_text(src.read_text().replace("trivial", "True.intro"))
    assert main(["preflight", str(tmp_path), "--receipt", str(path)]) == 2


def test_explicit_axiom_freedom_and_target_binding():
    from dataclasses import replace

    from test_ledger import BODY, fixture_checker, target

    from speccone.contracts import replay

    _, t = target()

    def clean(t, b):
        return dict(
            fixture_checker(t, b),
            axiom_report=f"'{t.refute_name}' does not depend on any axioms",
            reachable_axioms=[],
        )

    assert replay(t, BODY, clean).status == "verified"
    for new in [replace(t, proof_name="Other"), replace(t, proof_closure_digest="d" * 64)]:
        assert replay(new, BODY, lambda *args: clean(t, BODY)).status == "not_checked"
    assert replay(replace(t, proof_name=""), BODY, clean).status == "not_checked"


@pytest.mark.kernel
def test_real_archived_nanoda_payload_lacks_exit_status():
    import json
    from pathlib import Path

    from public_bundles import INDEX, corpus_root

    from speccone.receipts import _nanoda

    base = corpus_root()
    if base and (path := INDEX["minkowski"].repo(base) / "4k_replay_report.json").is_file():
        raw = json.loads(path.read_bytes())
        observations = json.loads(
            (Path(__file__).parents[1] / "benchmarks/paired-090.json").read_bytes()
        )
        native = next(s["native"] for s in observations["snapshots"] if s["expressions"] == 3514174)
        export = dict(stream_sha256=native["raw_sha256"], declarations=native["declarations"])
        assert len(raw["targets"]) == 41
        assert _nanoda(raw, set(raw["targets"]), "4k/1", export) == "export_only"
        assert "replay_exit_codes" not in raw
    else:
        raw = capture("nanoda_bin")["report"]
    assert (
        ingest_receipt(raw, snapshot_id="a" * 64, targets=raw["targets"])["status"] == "not_checked"
    )
