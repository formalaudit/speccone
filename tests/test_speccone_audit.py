"""Source and export regressions using only in-memory data and temporary projects."""

import asyncio
import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

from speccone.backends.software_bridge.unified_ledger import scan_if_software
from speccone.checks import scan
from speccone.diff import diff
from speccone.export_ir import ExportIR
from speccone.parser import Project
from speccone.rlvr_gate import (
    FrozenContract,
    RLVRSpecGate,
    RolloutTooLarge,
    make_trl_reward_func,
    make_verl_reward_fn,
    rerank_best_of_n,
)
from speccone.web.engine_bridge import check_single_snippet

BOUND = "structure StepBound (n : Nat) where\n  bound : n ≤ n + 1\n"
OLD = "theorem nextBound (n : Nat) (h : StepBound n) : n ≤ n + 1 := h.bound\n"
MAKE = "def build (n : Nat) : StepBound n := ⟨Nat.le_succ n⟩\n"
NEW = "theorem nextBound (n : Nat) : n ≤ n + 1 := (build n).bound\n"
ADV = (
    BOUND
    + """theorem reveal (n : Nat) (s : { h : StepBound (0 + n) // True }) :
    0 + n ≤ (0 + n) + 1 := s.val.bound

theorem move (n : Nat) (h : StepBound (0 + n)) : n ≤ n + 1 :=
  Eq.rec (motive := fun j _ => j ≤ j + 1) (reveal n ⟨h, trivial⟩) (Nat.zero_add n)

theorem nextBound (n : Nat) (h : StepBound (0 + n)) : n ≤ n + 1 := move n h
"""
)
MODULE = """module
def marker : Nat := 0
public theorem check (a b : Nat) (h : a = b ∧ a ≠ b) : False := h.2 h.1
"""
GOOD = "theorem goal : True := True.intro"
CONTRACT = FrozenContract("goal", "True")


def project(tmp_path, folder, main, lib=None):
    path = tmp_path / folder
    path.mkdir()
    (path / "Main.lean").write_text(main, encoding="utf-8")
    if lib is not None:
        (path / "Lib.lean").write_text(lib, encoding="utf-8")
    return path


@pytest.mark.parametrize("scope", ["include extra in", "include extra"])
def test_include_is_a_new_premise(tmp_path, scope):
    left = project(tmp_path, "a", BOUND + OLD)
    right = project(tmp_path, "b", BOUND + MAKE + f"variable (extra : False)\n{scope}\n" + NEW)
    changes = diff(left, right)["changes"]
    assert not any(c.get("decision") == "REPAIR_CANDIDATE" for c in changes)
    assert any(c["change"] == "new_input" for c in changes)


def test_include_cannot_leave_closure_unchanged(tmp_path):
    a = project(tmp_path, "a", GOOD)
    b = project(tmp_path, "b", "section\nvariable (h : False)\ninclude h\n" + GOOD + "\nend\n")
    change = diff(a, b)["changes"][0]
    assert change["type_changed"] and change["proof_closure_changed"]


def test_scope_ends_and_omit():
    p = Project(
        {
            "Main.lean": """section
variable (h : False)
include h in
theorem t : True := True.intro
theorem u : True := True.intro
include h
omit h in
theorem v : True := True.intro
theorem w : True := True.intro
end
theorem z : True := True.intro
"""
        }
    )
    assert [n for n, d in p.decls.items() if p.section_context(d)] == ["t", "w"]


def test_section_type_is_part_of_the_signature(tmp_path):
    def make(t):
        return project(tmp_path, t, f"variable (x : {t})\ntheorem t : x = x := rfl")

    assert diff(make("Nat"), make("Int"))["changes"][0]["type_changed"]


@pytest.mark.parametrize("scoped", ["", " in"])
def test_import_renaming_reaches_axiom(tmp_path, scoped):
    s = f"import Lib\nopen A renaming original → viaA{scoped}\ntheorem t : True := viaA\n"

    def make(folder, decl):
        return project(tmp_path, folder, s, "namespace A\n" + decl + "\nend A\n")

    a = make("a", "theorem original : True := True.intro")
    b = make("b", "axiom original : True")
    c = next(r for r in diff(a, b)["changes"] if r["root"] == "t")
    assert c["proof_closure_changed"] and c["trust"][-1] == "TRUST_BLOCK"


def test_external_open_change(tmp_path):
    def make(ns):
        return project(tmp_path, ns, f"open {ns} in\ntheorem t : gcd 2 4 = gcd 2 4 := rfl\n")

    assert diff(make("Nat"), make("Int"))["changes"][0]["proof_closure_changed"]


def test_ordinary_import_extends_and_export_alias(tmp_path):
    lib = """namespace N
structure Parent where
  ok : True
structure Child extends Parent where
  n : Nat
theorem leaf (c : Child) : True := c.ok
end N
export N (leaf)
"""
    p = project(
        tmp_path,
        "ext",
        "import Lib\nopen N\ntheorem t (c : Child) : True := leaf c",
        lib,
    )
    result = scan(p, roots=["t"])
    assert any(
        f["rule"] == "S2" and f["evidence"]["field_owner"] == "N.Parent" and "t" in f["roots"]
        for f in result["findings"]
    )


def test_adv_subtype_source_only(tmp_path):
    folder = project(tmp_path, "adv", ADV)

    def signals():
        return [f for f in scan(folder, roots=["nextBound"])["findings"] if f["rule"] == "S2"]

    assert any(
        f["declaration"] == "reveal"
        and f["evidence"]["field"] == "bound"
        and f["origin"] == "source_guess"
        for f in signals()
    )
    (folder / "Main.lean").write_text(ADV.replace("s.val.bound", "Nat.le_succ _"))
    assert not signals()


@pytest.mark.parametrize(
    "source,hidden",
    [
        ("module\n" + GOOD, True),
        ("private " + GOOD, True),
        ("module\npublic " + GOOD, False),
        ("module\npublic section\n" + GOOD + "\nend", False),
        ("module\npublic section\nend\n" + GOOD, True),
        ("module\npublic section\nprivate " + GOOD + "\nend", True),
        (GOOD, False),
    ],
)
def test_module_visibility(source, hidden):
    d = RLVRSpecGate().score_rollout(source, CONTRACT)
    assert d.hard_reject is hidden
    assert ("goal" in Project({"Main.lean": source}).headlines) is not hidden
    if hidden:
        with pytest.raises(ValueError):
            FrozenContract.from_reference(source, "goal")


def test_mixed_public_theorem(tmp_path):
    path = project(tmp_path, "mixed", MODULE)
    (path / "Tiny.dfy").write_text("method Hello() {}")
    out = scan_if_software(path)
    assert "check" in {r["root_name"] for r in out["rows"]}
    assert any(f["rule"] == "LEAN-T1" and f["declaration"] == "check" for f in out["findings"])


def test_malformed_pipe_has_same_exit_as_file(tmp_path):
    path = tmp_path / "Bad.lean"
    path.write_bytes(GOOD.encode() + b" -- \xff")
    cmd = [
        sys.executable,
        "-B",
        "-m",
        "speccone",
        "rlvr-check",
        "--theorem",
        "goal",
        "--signature",
        "True",
    ]
    env = dict(os.environ, PYTHONIOENCODING="utf-8:surrogateescape")
    root = Path(__file__).resolve().parents[1]
    for arg in [str(path), "-"]:
        r = subprocess.run(
            cmd + [arg], input=path.read_bytes(), capture_output=True, env=env, cwd=root
        )
        assert r.returncode == 2 and not r.stdout and b"Traceback" not in r.stderr
    r = subprocess.run(
        cmd + ["-"], input=GOOD.encode("utf-8-sig"), capture_output=True, env=env, cwd=root
    )
    assert r.returncode == 0 and json.loads(r.stdout)["reward"] == 1


def test_signature_let():
    header = "theorem t : let p := True; p"
    out = check_single_snippet(header + " := True.intro", header)
    assert out["signature"]["status"] == "match"
    assert out["summary"]["status"] == "REVIEW"
    assert (
        check_single_snippet(header + " := True.intro", header.replace("True", "False"))[
            "signature"
        ]["status"]
        == "mismatch"
    )


def test_callbacks_and_rank():
    bad = "private " + GOOD
    samples = [GOOD, bad, GOOD]
    reward = make_trl_reward_func(lambda completions, **kw: [0.5, 0.9, None], CONTRACT)
    assert reward(samples) == [0.5, 0.0, None]

    async def base(**kwargs):
        return dict(score=0.8, metadata="kept")

    verl = make_verl_reward_fn(base, CONTRACT)
    assert asyncio.run(verl("set", bad, "truth")) == dict(score=0, metadata="kept")
    assert [r.index for r in rerank_best_of_n(samples, [0, 1, 0], CONTRACT)] == [0, 2]
    assert rerank_best_of_n([bad], [0], CONTRACT) == []
    with pytest.raises(RolloutTooLarge):
        reward([GOOD, "x" * 65537, GOOD])
    with pytest.raises(ValueError):
        make_trl_reward_func(lambda **kw: [1])(samples)
    with pytest.raises(ValueError):
        RLVRSpecGate().filter_batch(samples, CONTRACT, [1, 1, float("nan")])


def test_multiline_unicode_where():
    hdr = "theorem keep\n  (α : Type)\n  (ξ : α) : ξ = ξ"
    src = hdr + " := localEq ξ\nwhere\n  localEq (x : α) : x = x := rfl"
    ctrl = FrozenContract("keep", " ".join(hdr.split()))
    assert not RLVRSpecGate().score_rollout(src, ctrl).hard_reject
    assert (
        RLVRSpecGate()
        .score_rollout(src.replace("(ξ : α)", "(ξ : α) (h : False)"), ctrl)
        .hard_reject
    )


# Small IR shapes to isolate evaluator behavior without needing a Lean installation.
def tiny_ir():
    ir = ExportIR()
    ids = {"": 0}

    def name(s):
        if s not in ids:
            pre, _, suffix = s.rpartition(".")
            parent = name(pre)
            ids[s] = len(ids)
            ir.add({"in": ids[s], "str": dict(pre=parent, str=suffix)})
        return ids[s]

    def expr(key, value):
        i = len(ir.tags)
        ir.add({"ie": i, key: value})
        return i

    sort = expr("sort", 0)
    x = expr("bvar", 0)
    y = expr("bvar", 1)

    def binder(n, body, k="lam"):
        return expr(k, dict(type=sort, body=body, name=name(n), binderInfo="default"))

    def app(c, *args):
        fn = expr("const", dict(name=name(c), us=[]))
        for a in args:
            fn = expr("app", dict(fn=fn, arg=a))
        return fn

    def decl(n, v, kind="thm", ty=sort, **kw):
        ir._decl(kind, dict(name=name(n), type=ty, value=v, **kw))

    for n, c, k in [("Eq", "Eq.refl", 0), ("R", "R.mk", 2)]:
        decl(n, None, "inductive", ctors=[name(c)])
        decl(
            c,
            None,
            "ctor",
            induct=name(n),
            numFields=k,
            numParams=2 if n == "Eq" else 0,
        )
    decl(
        "R.bound",
        binder("s", expr("proj", dict(idx=1, struct=x, typeName=name("R")))),
        "def",
    )
    decl("leaf", binder("r", app("R.bound", x)), ty=binder("r", sort, "forallE"))
    decl("alias", app("leaf"), ty=binder("r", sort, "forallE"))
    decl("Eq.mp", sort, "def")
    decl("cast", sort, "def")
    refl = app("Eq.refl", sort, sort)
    decl("via", binder("r", app("Eq.mp", sort, sort, refl, app("leaf"), x)))
    decl(
        "move",
        binder(
            "a",
            binder("b", app("R.bound", app("cast", sort, sort, refl, app("R.mk", y, x)))),
        ),
    )
    decl("stuck", binder("h", binder("r", app("Eq.mp", sort, sort, y, app("leaf"), x))))
    ir.finish()
    ir.stream_digest = "fixture"
    return ir


def test_imported_function_return_is_not_a_complete_empty_trace():
    ir = tiny_ir()
    assert ir.trace("alias")["result"] == ["r.bound"]
    cache = {}
    t = ir.trace("alias", symbols={"alias"}, cache=cache)
    assert t["status"] == "unknown" and any("boundary leaf" in s for s in t["unknown"])
    assert not cache


@pytest.mark.parametrize("n,expected", [("via", ["r.bound"]), ("move", ["b"])])
def test_reflexive_transport(n, expected):
    t = tiny_ir().trace(n)
    assert t["status"] == "may_flow" and t["result"] == expected


def test_nonreflexive_function_transport_abstains():
    assert tiny_ir().trace("stuck")["status"] == "unknown"
