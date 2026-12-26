import json

import pytest
from test_provenance import Terms

from speccone.demo import VERSIONS, unpack
from speccone.diff import diff
from speccone.obligation_match import kernel_result


@pytest.mark.parametrize(
    "body,linked",
    [
        ("(stepBound n).upper", True),
        ("by\n  let x := stepBound n\n  exact x.upper", True),
        ("by\n  let x := stepBound 0\n  exact Nat.le_succ n", False),
        ("by\n  let x := stepBound n\n  exact Nat.le_succ n", False),
        ("(stepBound 0).upper", False),
        ("consume n (stepBound n)", True),
        ("ignoreBound n (stepBound n)", False),
        ("(stepBound (n+1)).upper", False),
    ],
)
def test_backward_slice(tmp_path, body, linked):
    unpack(tmp_path)
    a, b = (tmp_path / v for v in VERSIONS[:2])
    with (b / "Repair.lean").open("a") as f:
        f.write("\ntheorem consume (n : Nat) (x : StepBound n) : n ≤ n + 1 := x.upper\n")
        f.write("theorem ignoreBound (n : Nat) (x : StepBound n) : n ≤ n + 1 := Nat.le_succ n\n")
    (b / "Main.lean").write_text(
        "import Repair\ntheorem nextBound (n : Nat) : n ≤ n + 1 := " + body
    )
    change = diff(a, b)["changes"][0]
    assert (change["change"] == "constructor_repair") == linked
    assert (change["decision"] == "REPAIR_CANDIDATE") == linked


def test_authorized_rename_and_new_instance(tmp_path):
    unpack(tmp_path)
    a, b = (tmp_path / v for v in VERSIONS[:2])
    for name in ("Main.lean", "speccone.json"):
        path = b / name
        path.write_text(path.read_text().replace("nextBound", "newName"))
    assert {r["change"] for r in diff(a, b)["changes"]} == {"added", "removed"}
    mapping = tmp_path / "approved.json"
    mapping.write_text(json.dumps({"nextBound": "newName"}))
    assert diff(a, b, renames=mapping)["changes"][0]["change"] == "constructor_repair"
    with pytest.raises(ValueError):
        diff(a, b, renames={"wrong": "newName"})
    path = b / "Main.lean"
    path.write_text(path.read_text().replace("(n : Nat)", "(n : Nat) [Fact (n ≤ n + 1)]"))
    assert "constructor_repair" not in {x["change"] for x in diff(a, b, renames=mapping)["changes"]}


def test_kernel_result_uses_correct_argument():
    for same in (True, False):
        t = Terms()
        t.decl("R", None, "inductive", ctors=[t.name("R.mk")], numParams=1)
        t.decl("R.mk", None, "ctor", induct=t.name("R"), numFields=1, numParams=1)
        t.decl("R.ok", t.lam("n", t.lam("self", t.proj(0, t.self_ref))), "def")
        t.decl("make", t.lam("n", t.app("R.mk", t.self_ref, t.sort)), "def")
        arg = t.self_ref if same else t.expr("natVal", "0")
        t.decl("root", t.lam("n", t.app("R.ok", t.self_ref, t.app("make", arg))))
        t.ir.finish()
        path = dict(record="R", field="ok", indices=["n"])
        result = kernel_result(t.ir, "root", dict(inputs=[dict(name="n")]), path)
        assert bool(result) == same


@pytest.mark.parametrize("keeps_record", [True, False])
def test_completely_disconnected_constructor(tmp_path, keeps_record):
    unpack(tmp_path)
    old, new = [tmp_path / v for v in VERSIONS[:2]]
    if keeps_record:
        (new / "Main.lean").write_text((old / "Main.lean").read_text())
    else:
        (new / "Main.lean").write_text(
            "theorem nextBound (n : Nat) (hn : n ≤ n + 1) : n ≤ n + 1 := hn"
        )
    changes = diff(old, new)["changes"]
    assert changes[0]["change"] == ("still_undisclosed" if keeps_record else "removed_unresolved")
    warning = changes[1]
    assert warning["change"] == "dead_constructor_unlinked"
    assert warning["producers"][0]["reachable"] is False
    assert warning["severity"] == "warning"
    assert not any(c["change"] == "constructor_repair" for c in changes)


def test_implicit_paper_path_cannot_escape(tmp_path):
    unpack(tmp_path)
    a, b = (tmp_path / v for v in VERSIONS[:2])
    (tmp_path / "main.tex").write_text("irrelevant")
    (b / "paper").symlink_to(tmp_path, target_is_directory=True)
    with pytest.raises(ValueError, match="escaped"):
        diff(a, b)
