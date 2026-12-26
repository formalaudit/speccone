"""Four packaged synthetic Lean projects. No subprocesses or downloads."""

from __future__ import annotations

from importlib.resources import files
from pathlib import Path
from tempfile import TemporaryDirectory

from .canonical import digest, sha
from .diff import compare, snapshot

VERSIONS = (
    "v1_smuggled_fail",
    "v2_repaired_pass",
    "v3_honest_conditional",
    "v4_dead_constructor_trap",
)


class _Snapshots(dict):
    """Keep pre-1.0 indexing compatible without duplicating entries in JSON."""

    def __missing__(self, key):
        aliases = {"v1_smuggled": VERSIONS[0], "v2_repaired": VERSIONS[1]}
        if key not in aliases:
            raise KeyError(key)
        return self[aliases[key]]


def unpack(dest):
    for version in VERSIONS:
        folder = Path(dest) / version
        folder.mkdir()
        for item in files(__package__).joinpath("snapshots").joinpath(version).iterdir():
            if item.is_file():
                (folder / item.name).write_bytes(item.read_bytes())
        if digest({p.name: sha(p.read_bytes()) for p in folder.iterdir()}) != PINS[version]:
            raise ValueError("demo contents changed")


def demo():
    with TemporaryDirectory(prefix="speccone-") as temp:
        unpack(temp)
        ledgers = [snapshot(Path(temp) / v) for v in VERSIONS]
    a, b, c, d = ledgers
    return dict(
        snapshots=_Snapshots(zip(VERSIONS, ledgers)),
        repair=compare(a, b),
        disclosure=compare(a, c),
        trap=compare(a, d),
    )


def render(data):
    repair = data["repair"]["changes"][0]
    scope = data["disclosure"]["changes"][0]
    trap = data["trap"]["changes"][0]
    producer = repair["producers"][0]
    name = repair["assumption"]
    field = name + "." + repair["old_fields"][name][0]
    values = [led["rows"][0] for led in data["snapshots"].values()]
    table = [
        ("", "v1 · open input", "v2 · repaired", "v3 · disclosed", "v4 · dead constructor"),
        ("Claim", *(r["declared_scope"] for r in values)),
        ("Input", "h : " + name, "none", "h : " + name, "hn : n ≤ n + 1"),
        ("Proof", "h.upper", producer["name"] + " n", "h.upper", "stepBound 0 (unused)"),
        ("Result", "h.upper", "(stepBound n).upper", "h.upper", "exact hn"),
        ("Review", *(r["outcome"] for r in values)),
    ]
    out = [
        "SpecCone  /  What Changed in the Proof?",
        "",
        "nextBound    ∀ n : Nat, n ≤ n + 1",
        "  ·  ".join(data["snapshots"]),
        "",
    ]
    out += ["  ".join(f"{x:<{w}}" for x, w in zip(r, (8, 19, 21, 18, 24))).rstrip() for r in table]
    out += [
        "",
        f"v1 → v2  {field}  ·  {repair['change']}",
        f"         import {Path(producer['file']).stem}  →  {producer['file']}:{producer['line']}  →  Nat.le_succ",
        f"v1 → v3  {scope['change']}  ·  the same input remains",
        "",
        f"v1 → v4  {trap['change']}  ·  hn supplies the conclusion",
        "",
        "Synthetic sources only  ·  no elaborated export  ·  no replayed witness",
    ]
    return "\n".join(out) + "\n"


PINS = {
    "v4_dead_constructor_trap": "c6133b459ed545f6eca208b0aa11dee21ec73f27d9699087d08aaf7d8059bff9",
    "v1_smuggled_fail": "bdc9a9f344d6e991f96ca9cb9f894906532f941b1addad48e784aec89cb2b72a",
    "v2_repaired_pass": "d072c6cda6d9d6e6740d021be6c1e1ecd0aeff924fabd34c5404d61518a52251",
    "v3_honest_conditional": "27a901f0f21a96e52f4569e572760d920d61588ef65c81a6936a8aa5f640a7fd",
}
