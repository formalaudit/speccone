"""Explicit local C++17 build and transient column bridge. Never run a project binary."""

from __future__ import annotations

import hashlib
import json
import os
import platform
import shlex
import shutil
import struct
import subprocess
import sys
import tempfile
import time
from array import array
from pathlib import Path

from ..canonical import reject, unique

SOURCE = Path(__file__).with_name("ir_walk.cpp")


def binary():
    pin = hashlib.sha256(SOURCE.read_bytes()).hexdigest()[:20]
    return (
        Path.home()
        / ".cache"
        / "speccone"
        / f"ir-walk-{platform.system()}-{platform.machine()}-{pin}"
    )


def _simdjson_flags():
    pkg = shutil.which("pkg-config")
    if pkg:
        env = dict(os.environ)
        if sys.platform == "darwin" and Path("/opt/homebrew/lib/pkgconfig").is_dir():
            cur = env.get("PKG_CONFIG_PATH", "")
            env["PKG_CONFIG_PATH"] = (
                f"/opt/homebrew/lib/pkgconfig:{cur}" if cur else "/opt/homebrew/lib/pkgconfig"
            )
        probe = subprocess.run(
            [pkg, "--cflags", "--libs", "simdjson"], capture_output=True, text=True, env=env
        )
        if probe.returncode == 0 and probe.stdout.strip():
            return shlex.split(probe.stdout)
    out = []
    if sys.platform == "darwin" and Path("/opt/homebrew/include/simdjson.h").is_file():
        out.extend(["-I/opt/homebrew/include", "-L/opt/homebrew/lib"])
    out.append("-lsimdjson")
    return out


def build():
    target = binary()
    target.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
    compiler = shutil.which(os.environ.get("CXX", "c++"))
    if not compiler:
        raise ValueError("C++17 compiler unavailable")
    flags = ["-std=c++17", "-O3", "-DNDEBUG"]
    if sys.platform != "darwin":
        flags.append("-pthread")
    simd = _simdjson_flags()
    cflags = [f for f in simd if not f.startswith(("-l", "-L", "-Wl"))]
    ldflags = [f for f in simd if f.startswith(("-l", "-L", "-Wl"))]
    cmd = [compiler, *flags, *cflags, str(SOURCE), *ldflags, "-lz"]
    with tempfile.TemporaryDirectory(dir=target.parent) as tmp:
        out = Path(tmp) / "ir-walk"
        run = subprocess.run([*cmd, "-o", str(out)], capture_output=True, text=True)
        if run.returncode:
            raise ValueError(f"native build failed: {run.stderr[-3000:]}")
        out.chmod(0o700)
        out.replace(target)
    return target


def available():
    path = binary()
    return path.is_file() and not path.is_symlink() and os.access(path, os.X_OK)


def _words(stream, count):
    values = array("I")
    values.fromfile(stream, count)
    return values


class _Extra(dict):
    """Sparse raw attributes, indexed by expression. Decode only when referenced."""

    def __init__(self, ir, offsets, data):
        self.tags = ir.tags
        self.names = ir.names
        self.offsets = offsets
        self.data = data

    def __missing__(self, i):
        from ..export_ir import CONST, FORALL, LAM, LET, MDATA, PROJ, TAGS

        start = self.offsets[i]
        if start == 0xFFFFFFFF:
            raise KeyError(i)
        tag = self.tags[i]
        if tag == PROJ:
            return start
        end = self.data.index(b"\n", start)
        x = json.loads(self.data[start:end])[TAGS[tag]]
        if tag == CONST:
            x = x["us"]
        elif tag in (FORALL, LAM, LET):
            del x["type"], x["body"]
            x["name"] = self.names[x["name"]]
        elif tag == MDATA:
            x = x["data"]
        self[i] = x
        return x

    def get(self, i, default=None):
        return default if self.offsets[i] == 0xFFFFFFFF else self[i]


def _indices(ir, path):
    data = memoryview(path.read_bytes()).cast("I")
    at = 0

    def read():
        nonlocal at
        size = data[at]
        at += 1 + size
        return data[at - size : at]

    ir.native_calls = {}
    ir.native_sites = {}
    for name, d in ir.decls.items():
        for part, count in (("type", 1), ("value", int(d.value is not None) + len(d.rules))):
            calls, projs, sites = set(), [], []
            for _ in range(count):
                calls.update(map(ir.names.__getitem__, read()))
                projs.extend(read())
                sites.extend(read())
            if part == "value":
                ir.native_calls[name] = calls
                if sites:
                    ir.native_sites[name] = list(dict.fromkeys(sites))
            key = name, part
            refs = calls.union(ir.names[ir.b[i]] for i in projs)
            if part == "value":
                refs.update(d.constructors)
            ir._refs[key] = refs
            ir._projections[key] = list(dict.fromkeys(projs))
    if at != len(data):
        raise ValueError("inconsistent native references")


def load(path):
    from ..export_ir import ExportIR

    ir = ExportIR()
    with tempfile.TemporaryDirectory(prefix="speccone-ir-") as tmp:
        dest = Path(tmp)
        start = time.perf_counter()
        try:
            run = subprocess.run([str(binary()), str(path), tmp], capture_output=True, timeout=300)
        except subprocess.TimeoutExpired as exc:
            raise ValueError("native IR time limit") from exc
        elapsed = time.perf_counter() - start
        if run.returncode:
            err = run.stderr.decode(errors="replace")[-500:].strip()
            raise ValueError(f"Invalid native export: {err or f'exit status {run.returncode}'}")
        stats = json.loads(run.stdout)
        ir.native_stats = dict(stats, wall_s=elapsed)
        n = stats["expressions"]
        with (dest / "columns").open("rb") as f:
            ir.tags = bytearray(f.read(n))
            ir.a, ir.b, ir.loose, offsets = (_words(f, n) for _ in range(4))
            ir._proj_ids = _words(f, _words(f, 1)[0])
            if f.read(1):
                raise ValueError("inconsistent column length")
        ir.extra = _Extra(ir, offsets, (dest / "extra").read_bytes())
        decode = json.JSONDecoder(object_pairs_hook=unique, parse_constant=reject).decode
        with (dest / "meta").open(encoding="utf-8") as f:
            ir.meta = decode(next(f))["meta"]
            for line in f:
                ir.add(decode(line))
        if stats["declarations"] != len(ir.decls) or stats["unbound"]:
            raise ValueError("inconsistent native declarations")
        ir.finish()
        _indices(ir, dest / "refs")
        # Native symbolic transfers are indexed by expression ID, so shared
        # bodies also share their transfer. A missing entry uses normal eval.
        ir.native_transfers = {}
        words = memoryview((dest / "transfers").read_bytes()).cast("I")
        pos = 0
        while pos < len(words):
            root, count = words[pos : pos + 2]
            pos += 2
            if root >= n or not 4 <= count <= 132 or pos + count > len(words):
                raise ValueError("inconsistent native transfer")
            ir.native_transfers[root] = words[pos : pos + count]
            pos += count
        ir.native_binders = (dest / "binders").read_bytes()
        if len(ir.native_binders) != stats["bound_paths"] * 44:
            raise ValueError("inconsistent native provenance")
        return ir


def projection_sites(ir, root):
    """Lexical sites only. Do not promote these to interprocedural flow."""
    for n, part, site, proj, body, obj, field, base, depth, binder, label in struct.iter_unpack(
        "=11I", ir.native_binders
    ):
        if ir.names[n] == root:
            yield dict(
                part=part,
                expr=site,
                projection=ir.names[proj],
                body=body,
                record=ir.names[obj],
                field=field,
                receiver=base,
                index=depth,
                binder=binder,
                name=ir.names[label],
            )
