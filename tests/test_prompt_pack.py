"""Source fidelity, scoped evidence, byte budgets and proof-body-only handoff."""

import copy
import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

from speccone.canonical import digest
from speccone.checks import scan
from speccone.demo import VERSIONS, unpack
from speccone.prompt_pack import MAX_BYTES, build_packet, compact, fill_refutation, markdown

ROOT = Path(__file__).resolve().parents[1]
DEMO = ROOT / "speccone/snapshots"
CLASSES = ROOT / "tests/fixtures/typeclasses"


def cli(path, root, *options, check=True, seed="1"):
    return subprocess.run(
        [
            sys.executable,
            "-S",
            "-B",
            "-m",
            "speccone",
            "prompt-pack",
            str(path),
            "--root",
            root,
            *options,
        ],
        capture_output=True,
        cwd=ROOT,
        check=check,
        timeout=20,
        env=dict(os.environ, PYTHONHASHSEED=seed, PYTHONPATH=""),
    )


def source(path, text):
    (path / "Main.lean").write_text(text, encoding="utf-8")
    return path


def test_cli_full_packet_has_stable_evidence_and_no_ambient_paths(tmp_path):
    unpack(tmp_path)
    demo = DEMO / VERSIONS[0]
    result = cli(demo, "nextBound")
    packet = json.loads(result.stdout)
    assert not result.stderr and result.stdout.endswith(b"\n")
    assert (
        result.stdout
        == cli(tmp_path / VERSIONS[0], "nextBound", "--format", "json", seed="998").stdout
    )
    assert packet == build_packet(demo, "nextBound")
    assert packet["schema"] == "speccone.prompt-pack/1" and not packet["truncated"]
    assert str(ROOT).encode() not in result.stdout
    assert packet["semantic_closure"] == ["StepBound", "nextBound"]
    assert [item["rule"] for item in packet["findings"]] == ["S1", "S2"]
    assert packet["assumptions"][0]["producer_status"] == "unlocated"
    assert packet["claims"][0]["quote"] == (demo / "Claim.md").read_text().strip()
    assert packet["claims"][0]["scope"] == "full"
    for d in packet["declarations"]:
        lines = (demo / d["file"]).read_text().splitlines()
        assert "\n".join(lines[d["line"] - 1 : d["end_line"]]) == d["source"]
    ledger = scan(demo, mapping=demo / "speccone.json")["ledger"]
    frozen = packet["refutation_contract"]
    assert frozen["target"]["snapshot_id"] == ledger["snapshot_id"]
    assert frozen["target"]["proof_closure_digest"] == ledger["rows"][0]["proof_closure_digest"]
    assert frozen["target_sha256"] == digest(frozen["target"])
    assert frozen["status"] == "not_checked"
    assert (
        frozen["lean_skeleton"] == "example : (¬ (∀ (n : Nat) (h : StepBound n), n ≤ n + 1)) := ?_"
    )


def test_cli_markdown_is_consistent_with_json():
    packet = build_packet(CLASSES / "clean", "checked")
    rendered = cli(CLASSES / "clean", "checked", "--format", "md").stdout.decode()
    assert rendered == markdown(packet) + "\n"
    assert "Defs.lean:2–3" in rendered and "Proofs.lean:3–4" in rendered
    assert "Audit.Bound n" in rendered and "boundAt" in rendered
    assert packet["refutation_contract"]["target_sha256"] in rendered
    assert "∀ (n : Nat) [inst : Bound n], n ≤ n + 1" in rendered
    assert packet["refutation_contract"]["target"]["opens"] == ["Audit"]
    assert packet["candidate_constructors"][0]["name"] == "boundAt"
    assert not packet["candidate_constructors"][0]["reachable"]
    assert packet["local_instances"][0]["status"] == "candidate"
    assert packet["local_instances"][0]["candidates"][0]["end_line"] == 4


def test_reachable_constructor_and_relevant_source_only(tmp_path):
    repo = shutil.copytree(DEMO / VERSIONS[1], tmp_path / "sample")
    (repo / "Noise.lean").write_text("theorem decoy : False := by sorry\n" + "-- unused\n" * 50000)
    packet = build_packet(repo, "nextBound")
    assert "decoy" not in compact(packet) and "Noise.lean" not in compact(packet)
    assert packet["claims"][0]["file"] == "Claim.md"
    assert not packet["findings"] and packet["semantic_closure"] == ["nextBound"]
    (c,) = packet["candidate_constructors"]
    assert c["reachable"] and c["name"] == "stepBound" and c["file"] == "Repair.lean"
    assert c["line"] == c["end_line"] == 3
    assert len(compact(packet).encode()) < 4096


def test_unavailable_instance_retains_reasons_and_projection():
    packet = build_packet(CLASSES / "adversarial", "unreachableLocal")
    (instance,) = packet["local_instances"]
    assert instance["status"] == "unlocated"
    assert instance["excluded"][0]["reason"] == "out_of_scope"
    assert [f["rule"] for f in packet["findings"]] == ["S1", "S2"]
    assert "omitted" not in compact(packet)


def test_multi_root_mapping_filtered_and_anchor_checked(tmp_path):
    source(tmp_path, "theorem a : True := trivial\ntheorem b : 2 = 2 := rfl\n")
    doc = tmp_path / "Notes.md"
    doc.write_text("π\nShared clause\nSecond only")
    mapping = tmp_path / "map.json"
    mapping.write_text(
        json.dumps(
            [
                dict(
                    file="Notes.md",
                    quote="Shared clause",
                    roots=["a", "b"],
                    scope="partial",
                    clause="both",
                ),
                dict(
                    file="Notes.md", quote="Second only", roots=["b"], scope="full", clause="second"
                ),
            ]
        )
    )
    result = cli(tmp_path, "a", "--mapping", "map.json", "--claim", "The first theorem.")
    packet = json.loads(result.stdout)
    supplied, shared = packet["claims"]
    assert supplied["quote"] == "The first theorem."
    assert shared["line"] == 2 and shared["scope"] == "partial" and shared["clause"] == "both"
    assert "Second only" not in compact(packet) and not packet["findings"]
    doc.write_text("π\nChanged clause\nSecond only")
    result = cli(tmp_path, "a", "--mapping", str(mapping), check=False)
    assert result.returncode == 2 and not result.stdout and b"missing quote" in result.stderr


def test_unresolved_mapping_keeps_engine_name_and_packet_code(tmp_path):
    source(tmp_path, "theorem t : 0 = 0 := rfl\n")
    tex = tmp_path / "paper.tex"
    tex.write_text(
        r"\begin{theorem}\lean{t} First.\end{theorem}"
        + "\n"
        + r"\begin{theorem}Unrelated.\end{theorem}"
    )
    packet = build_packet(tmp_path, "t", tex=tex)
    assert "Unrelated" not in compact(packet)
    (finding,) = [f for f in packet["findings"] if f.get("code") == "S7"]
    assert finding["rule"] == "unresolved_mapping" and finding["file"] == "paper.tex"
    assert "S7 warning paper.tex:1" in markdown(packet)


@pytest.mark.parametrize(
    "text,goal",
    [
        ('theorem t : "x" = "y" := by sorry', '¬ ("x" = "y")'),
        ('theorem t : "-- hello" = "a := b" := by sorry', '¬ ("-- hello" = "a := b")'),
        ("theorem t : let a := 1; a = a := rfl", "¬ (let a := 1; a = a)"),
        ("theorem t (n : Nat) -- input\n : n = n -- goal\n := rfl", "¬ (∀ (n : Nat), n = n)"),
        (
            "section\nvariable (n : Nat) (h : n = n)\ninclude h\ntheorem t : n = n := h\nend",
            "¬ (∀ (n : Nat) (h : n = n), n = n)",
        ),
        ("@[simp] lemma t {α : Type} (x : α) : x = x := rfl", "¬ (∀ {α : Type} (x : α), x = x)"),
        ("theorem t : ∀ x : Nat, x = x := by simp", "¬ (∀ x : Nat, x = x)"),
    ],
)
def test_frozen_goal_keeps_literals_and_all_binders(tmp_path, text, goal):
    packet = build_packet(source(tmp_path, text), "t")
    assert packet["refutation_contract"]["target"]["expected_goal"] == goal


def test_adv4_does_not_accept_a_different_declaration_or_goal(tmp_path):
    source(tmp_path, "theorem target : 3 < 5 := by decide")
    frozen = build_packet(tmp_path, "target")["refutation_contract"]
    reply = dict(target_sha256=frozen["target_sha256"], proof_body="rfl")
    # A rendered string has no proof status. At this fixed type rfl cannot elaborate.
    assert fill_refutation(frozen, reply) == "example : (¬ (3 < 5)) := rfl"
    assert frozen["status"] == "not_checked"
    for bad in (
        "theorem unrelated : 1 + 1 = 2 := rfl",
        "by sorry",
        "by admit",
        "by decide\nexample : True := trivial",
        "by decide\n#check target",
        "?_",
    ):
        with pytest.raises(ValueError):
            fill_refutation(frozen, dict(reply, proof_body=bad))
    for spoof in (
        dict(reply, goal="True"),
        dict(reply, target_sha256="0" * 64),
        {"proof_body": "rfl"},
    ):
        with pytest.raises(ValueError):
            fill_refutation(frozen, spoof)
    tampered = copy.deepcopy(frozen)
    tampered["target"]["expected_goal"] = "True"
    with pytest.raises(ValueError):
        fill_refutation(tampered, reply)
    source(tmp_path, "theorem target : 3 < 5 := by exact (by decide)")
    updated = build_packet(tmp_path, "target")["refutation_contract"]
    assert frozen["target_sha256"] != updated["target_sha256"]
    with pytest.raises(ValueError):
        fill_refutation(updated, reply)


@pytest.mark.parametrize("fmt", ["json", "markdown"])
def test_unicode_truncation_retains_anchor_and_target(tmp_path, fmt):
    text = "theorem t : 3 ≤ 5 := by\n  -- " + "证据" * 5000 + "\n  decide"
    source(tmp_path, text)
    output = cli(tmp_path, "t", "--max-bytes", "2048", "--format", fmt).stdout
    assert len(output) <= 2048
    assert "example : (¬ (3 ≤ 5)) := ?_" in output.decode()
    packet = build_packet(tmp_path, "t", max_bytes=2048, format=fmt)
    assert packet["truncated"] and packet["omitted"]["bodies"] == 1
    assert packet["declarations"][0]["end_line"] == 3
    assert (
        packet["refutation_contract"]
        == build_packet(tmp_path, "t", max_bytes=MAX_BYTES)["refutation_contract"]
    )


def test_fails_closed_when_goal_alone_exceeds_budget(tmp_path):
    source(tmp_path, "theorem t : True" + " ∧ True" * 300 + " := by sorry")
    result = cli(tmp_path, "t", "--max-bytes", "1024", check=False)
    assert result.returncode == 2 and not result.stdout and b"frozen target" in result.stderr


def test_reject_unknown_ambiguous_and_non_theorem(tmp_path):
    for text in (
        "def t : Nat := 1",
        "theorem different : True := trivial",
        "theorem t : True := trivial\ntheorem t : True := trivial",
        "theorem t := True.intro",
    ):
        source(tmp_path, text)
        with pytest.raises(ValueError):
            build_packet(tmp_path, "t")
    result = cli(tmp_path, "t", "--max-bytes", "-1", check=False)
    assert result.returncode == 2 and not result.stdout


def test_untrusted_markdown_fences_and_table_cells(tmp_path):
    source(tmp_path, "theorem t : True := by\n  /-\n~~~~~\n<script>\n-/\n  trivial")
    output = markdown(build_packet(tmp_path, "t", claim="~~~\n## forged section"))
    assert "~~~~~~lean\n" in output and "~~~~\n~~~\n## forged section\n~~~~" in output


def test_scope_diagnostics_and_multiline_attribute_anchor(tmp_path):
    (tmp_path / "A.lean").write_text("theorem duplicate : True := trivial")
    (tmp_path / "B.lean").write_text("theorem duplicate : True := trivial")
    source(tmp_path, "\n@[simp]\ntheorem root : 1 = 1 := rfl\n")
    assert scan(tmp_path)["diagnostics"]
    packet = build_packet(tmp_path, "root")
    assert packet["diagnostics"] == []
    (declaration,) = packet["declarations"]
    assert (declaration["line"], declaration["end_line"]) == (2, 3)
    assert declaration["declaration_line"] == 3


def test_large_direct_proofs_keep_headers_and_do_not_hide_evidence(tmp_path):
    filler = "  skip\n" * 120
    source(
        tmp_path,
        "theorem helper : True := by\n" + filler + "  trivial\n"
        "theorem unsafeHelper : True := by\n" + filler + "  sorry\n"
        "theorem t : True ∧ True := ⟨helper, unsafeHelper⟩",
    )
    packet = build_packet(tmp_path, "t")
    decls = {d["name"]: d for d in packet["declarations"]}
    assert decls["helper"]["excerpt"] == "header"
    assert decls["helper"]["source"] == "theorem helper : True"
    assert decls["helper"]["source_end_line"] == 1
    assert decls["helper"]["end_line"] == 122
    assert decls["unsafeHelper"]["source"].endswith("sorry")
    assert packet["findings"][0]["rule"] == "S0"
    assert "header only" in markdown(packet)
    assert not packet["truncated"]
