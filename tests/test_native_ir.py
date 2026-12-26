import gzip
import json

import pytest

from speccone import native
from speccone.export_ir import load_export
from speccone.reverse_index import ReverseIndex


def fixture(idx=0, version="4.35.0"):
    names = ["R", "mk", "self", "vol_cut", "other", "x", "helper0", "helper1", "helper2", "root"]
    rows = [dict(meta=dict(format=dict(version="3.1.0"), lean=dict(version=version)))]
    rows.extend(
        {"in": i, "str": {"str": n, "pre": 1 if n in ("mk", "vol_cut", "other") else 0}}
        for i, n in enumerate(names, 1)
    )
    rows.extend(
        [
            {"ie": 0, "sort": 0},
            {"ie": 1, "bvar": 0},
            {"ie": 2, "const": {"name": 1, "us": []}},
            {
                "inductive": {
                    "types": [dict(name=1, type=0, ctors=[2])],
                    "ctors": [dict(name=2, induct=1, type=0, numFields=2)],
                    "recs": [],
                }
            },
        ]
    )
    for i in range(2):
        rows.extend(
            [
                dict(ie=3 + 2 * i, proj=dict(typeName=1, struct=1, idx=i)),
                dict(ie=4 + 2 * i, lam=dict(type=2, name=3, binderInfo="default", body=3 + 2 * i)),
                {"def": dict(name=4 + i, type=0, value=4 + 2 * i)},
            ]
        )
    for i in range(4):
        j = 7 + 3 * i
        rows.extend(
            [
                dict(ie=j, const=dict(name=6 + i if i else 4 + idx, us=[])),
                dict(ie=j + 1, app=dict(fn=j, arg=1)),
                dict(ie=j + 2, lam=dict(name=6, type=2, binderInfo="default", body=j + 1)),
                dict(thm=dict(name=7 + i, type=0, value=j + 2)),
            ]
        )
    return rows


def write(path, rows):
    data = "\n".join(map(json.dumps, rows)).encode()
    path.write_bytes(gzip.compress(data) if path.suffix == ".gz" else data)
    return path


def backends():
    return ["python", "native"] if native.available() else ["python"]


@pytest.mark.parametrize("suffix", [".ndjson", ".ndjson.gz"])
def test_transitive_cache_native_parity(tmp_path, suffix):
    path = tmp_path / ("test" + suffix)
    cache = {}
    for idx in (0, 1):
        write(path, fixture(idx))
        pure = load_export(path, backend="python")
        for backend in backends():
            ir = load_export(path, backend=backend)
            assert ir.fingerprints("root") == pure.fingerprints("root")
            assert ir.audit("root") == pure.audit("root")
            assert ir.trace("root") == pure.trace("root")
            assert ir.trace("root", cache=cache)["result"] == [("x.vol_cut", "x.other")[idx]]
            assert len(cache) == idx + 1
            assert ReverseIndex(ir=ir).calls == ReverseIndex(ir=pure).calls
            assert [ir.expr(i) for i in range(len(ir.tags))] == [
                pure.expr(i) for i in range(len(pure.tags))
            ]
            if backend == "native":
                assert ir.native_stats["unbound"] == 0
                assert any(
                    x["name"] == "x" and x["field"] == idx
                    for x in native.projection_sites(ir, "helper0")
                )


def test_fallback_no_compiler_or_binary(tmp_path, monkeypatch):
    monkeypatch.setattr(native, "binary", lambda: tmp_path / "absent")
    monkeypatch.delenv("SPECCONE_IR_BACKEND", raising=False)
    path = write(tmp_path / "proof.ndjson", fixture())
    assert load_export(path).trace("root")["result"] == ["x.vol_cut"]
    with pytest.raises(ValueError):
        load_export(path, backend="native")


@pytest.mark.parametrize(
    "mutant",
    [
        "duplicate",
        "bad_level",
        "future",
        "version",
        "unbound",
        "bad_rule",
        "lost_meta",
        "invalid_binder",
        "bad_name",
        "projection",
        "truncated",
    ],
)
def test_invalid_graph_rejected(tmp_path, mutant):
    rows = fixture()
    if mutant == "bad_level":
        rows[11]["sort"] = 21
    if mutant == "future":
        rows[14] = {"ie": 3, "app": {"fn": 42, "arg": 2}}
    if mutant == "version":
        rows[0]["meta"]["format"]["version"] = "8.0"
    if mutant == "unbound":
        rows[-1]["thm"]["value"] = 1
    if mutant == "bad_rule":
        rows[14]["inductive"]["recs"] = [dict(name=3, type=0, rules=[dict(ctor=2, rhs=900)])]
    if mutant == "lost_meta":
        rows.pop(0)
    if mutant == "invalid_binder":
        rows[-2]["lam"]["binderInfo"] = "unknown"
    if mutant == "bad_name":
        rows[-2]["lam"]["name"] = 200
    if mutant == "projection":
        rows[15]["proj"]["idx"] = 3
    path = write(tmp_path / "x.ndjson.gz", rows)
    if mutant == "duplicate":
        path.write_bytes(
            gzip.compress(
                gzip.decompress(path.read_bytes()).replace(b'"sort": 0', b'"sort": 1, "sort": 0')
            )
        )
    if mutant == "truncated":
        path.write_bytes(path.read_bytes()[:-5])
    for backend in backends():
        with pytest.raises((ValueError, EOFError)):
            load_export(path, backend=backend)


def test_missing_body_retains_frontier(tmp_path):
    rows = fixture()
    del rows[-13]["thm"]["value"]
    path = write(tmp_path / "proof.ndjson", rows)
    for backend in backends():
        ir = load_export(path, backend=backend)
        assert ir.trace("root")["status"] == "unknown"
        assert ir.fingerprints("root")["proof_frontier"] == {"helper0": "missing value"}


def test_ids_and_export_versions_do_not_alias_cache(tmp_path):
    # Insert an unrelated node before all fixture terms and rewrite expression references.
    rows = fixture()
    source = write(tmp_path / "base.ndjson", rows)
    for row in rows[11:]:
        if "ie" in row:
            row["ie"] += 1
        for k in ("lam", "proj", "def", "thm", "app"):
            if k in row:
                for field in ("type", "body", "struct", "value", "fn", "arg"):
                    if field in row[k]:
                        row[k][field] += 1
        if "inductive" in row:
            for group in ("types", "ctors"):
                row["inductive"][group][0]["type"] += 1
    rows.insert(11, {"ie": 0, "sort": 0})
    shifted = write(tmp_path / "shifted.ndjson", rows)
    for backend in backends():
        a, b = [load_export(f, backend=backend) for f in (source, shifted)]
        assert a.fingerprints("root") == b.fingerprints("root")
        cache = {}
        results = [ir.trace("root", cache=cache) for ir in (a, b)]
        assert len(cache) == 2 and results[0]["result"] == results[1]["result"]
        assert results[0]["edges"] != results[1]["edges"]
        results[0]["result"].clear()
        assert a.trace("root", cache=cache)["result"] == ["x.vol_cut"]


def test_cache_is_disabled_for_incomplete_result(tmp_path):
    path = write(tmp_path / "proof.ndjson", fixture())
    for backend in backends():
        ir = load_export(path, backend=backend)
        memo = {}
        assert ir.trace("root", budget=1, cache=memo)["status"] == "unknown"
        assert not memo
