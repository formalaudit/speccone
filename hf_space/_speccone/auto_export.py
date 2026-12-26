"""Opt-in Lake execution for trusted directories only. Never imported by a static scan."""

from __future__ import annotations

import json
import math
import os
import re
import shutil
import signal
import subprocess
import tempfile
import threading
import time
from pathlib import Path

from .canonical import digest, file_hash
from .export_ir import load_export
from .parser import ID, MAX_FILE, excluded_path, read_sources

_LIMIT = 4096
_CONFIGS = ("lakefile.lean", "lakefile.toml", "lean-toolchain", "lake-manifest.json")


class _Failure(Exception):
    def __init__(self, message, status="failed"):
        super().__init__(message)
        self.status = status


def _remaining(deadline):
    left = deadline - time.monotonic()
    if left <= 0:
        raise _Failure("export deadline exceeded", "timeout")
    return left


def _run(argv, root, deadline, *, output=None, probe=False):
    """Drain diagnostics concurrently, even when the child floods both pipes.

    Send NDJSON straight to a private file. A Lake process can leave children
    holding stderr open, so give the pipe readers the same wall-clock deadline.
    """
    _remaining(deadline)
    stdout = subprocess.PIPE if probe else subprocess.DEVNULL if output is None else output
    proc = subprocess.Popen(
        argv,
        cwd=root,
        shell=False,
        stdin=subprocess.DEVNULL,
        stdout=stdout,
        stderr=subprocess.PIPE,
        start_new_session=os.name == "posix",
    )
    err, version = bytearray(), bytearray()

    def drain(stream, buf):
        with stream:
            for chunk in iter(lambda: stream.read(8192), b""):
                buf.extend(chunk[: _LIMIT - len(buf)])

    readers = []
    try:
        for stream, buf in ((proc.stderr, err), (proc.stdout, version)):
            if stream is not None:
                reader = threading.Thread(target=drain, args=(stream, buf), daemon=True)
                reader.start()
                readers.append(reader)
        proc.wait(timeout=_remaining(deadline))
        for reader in readers:
            reader.join(timeout=_remaining(deadline))
            if reader.is_alive():
                raise _Failure("export pipe deadline exceeded", "timeout")
    except BaseException as exc:
        try:
            if os.name == "posix":
                os.killpg(proc.pid, signal.SIGKILL)
            else:
                proc.kill()
        except ProcessLookupError:
            pass
        proc.wait()
        if isinstance(exc, subprocess.TimeoutExpired):
            raise _Failure("export deadline exceeded", "timeout") from None
        raise
    if probe:
        # The Lean 4.36 executable prints a metadata record for --version.
        # Older binaries that have no version option are still pinned by SHA-256.
        return bytes(version).decode(errors="replace").strip() if not proc.returncode else ""
    if proc.returncode:
        detail = bytes(err).decode(errors="replace").replace(str(root), ".")
        detail = " ".join("".join(c if c.isprintable() else " " for c in detail).split())
        raise _Failure(f"lake {argv[1]} exited {proc.returncode}: {detail}")


def _config(root):
    pins = {}
    for name in _CONFIGS:
        path = root / name
        if path.is_symlink() or (path.exists() and not path.is_file()):
            raise _Failure(f"unsafe project file {name}")
        if path.is_file():
            if path.stat().st_size > MAX_FILE:
                raise _Failure(f"oversized project file {name}")
            pins[name] = file_hash(path)
    return pins


def _targets(root, project, lakefile):
    """Resolve the module defining each requested root, including common srcDir layouts."""
    config = (root / lakefile).read_text(encoding="utf-8-sig")
    dirs = re.findall(r'(?m)^\s*srcDir\s*(?::=|=)\s*"([^"]+)"', config)
    prefixes = sorted({Path(s) for s in dirs}, key=lambda s: (-len(s.parts), str(s)))
    modules = set()
    roots = project.headlines
    if not roots:
        raise _Failure("no theorem roots to export")
    for name in roots:
        path = Path(project.decls[name].file)
        if not (root / path).is_file() or not (root / path).resolve().is_relative_to(root):
            raise _Failure("automatic export requires local Lean sources")
        for prefix in prefixes:
            if path.is_relative_to(prefix):
                path = path.relative_to(prefix)
                break
        parts = path.with_suffix("").parts
        if not parts or not all(re.fullmatch(r"[^\W\d][\w'?!₀-₉]*", s) for s in parts):
            raise _Failure("unsupported module path")
        if not re.fullmatch(ID, name):
            raise _Failure("unsupported theorem name")
        modules.add(".".join(parts))
    # Keep bare Lake environments usable with precompiled modules or wrappers.
    registered = re.search(
        r"(?m)^\s*(?:\[\[lean_(?:lib|exe)\]\]|(?:@\[[^\]]+\]\s*)?lean_(?:lib|exe)\b)", config
    )
    return sorted(modules), bool(registered)


def _load(path, roots):
    ir = load_export(path)
    for name in roots:
        decl = ir.decls.get(name)
        if not decl or decl.kind != "thm" or decl.value is None:
            raise _Failure(f"missing theorem body for {name}")
        deps = ir.dependencies(name)
        if deps.difference(ir.decls) or deps.intersection(ir.frontier):
            raise _Failure(f"incomplete export for {name}")
    return ir


def _cached(path, stamp, roots):
    if not (path.is_file() and stamp.is_file()) or stamp.stat().st_size != 64:
        return None
    if stamp.read_bytes() != file_hash(path).encode():
        return None
    return _load(path, roots)


def auto_export(repo, project, *, timeout=120, cache=None, binary=None, strict=False):
    """Return (IR, pinned file, diagnostics). Never grant replay or source equality."""
    if not math.isfinite(timeout) or timeout <= 0 or timeout > threading.TIMEOUT_MAX:
        raise ValueError("export timeout must be positive and finite")
    deadline = time.monotonic() + timeout
    info = {"evidence_tier": "source_fallback"}
    try:
        root = Path(repo).resolve(strict=True)
        if not root.is_dir():
            raise _Failure("expected a Lake project directory", "no_lakefile")
        pins = _config(root)
        lakefile = next((f for f in _CONFIGS[:2] if f in pins), None)
        if not lakefile:
            raise _Failure("no lakefile.lean or lakefile.toml", "no_lakefile")
        lake = shutil.which("lake")
        tool = shutil.which(str(binary) if binary is not None else "lean4export")
        if not lake or not tool:
            missing = "lake" if not lake else "lean4export"
            hint = " (or specify --lean4export-bin)" if lake else ""
            raise _Failure(f"{missing} executable unavailable{hint}", "missing_tool")
        # Resolve against the operator's PATH before Lake changes cwd or prepends .lake/bin.
        lake, tool = os.path.abspath(lake), os.path.abspath(tool)
        modules, build = _targets(root, project, lakefile)
        info["modules"] = modules
        base = Path(cache) if cache is not None else Path.home() / ".cache/speccone/exports"
        if excluded_path(base):
            raise _Failure("unsafe export cache")
        base.mkdir(parents=True, exist_ok=True, mode=0o700)
        base = base.resolve(strict=True)
        version = _run([tool, "--version"], root, deadline, probe=True)
        tool_pin = file_hash(tool)

        def paths(config):
            key = digest(
                ["export/1", project.hashes, config, modules, project.headlines, tool_pin, version]
            )
            info["cache_key"] = key
            path, stamp = base / (key + ".ndjson"), base / (key + ".sha256")
            for entry in (path, stamp):
                if entry.is_symlink() or (entry.exists() and not entry.is_file()):
                    raise _Failure("unsafe export cache entry")
            return path, stamp

        path, stamp = paths(pins)
        ir = _cached(path, stamp, project.headlines)
        if ir is not None:
            status = "cache_hit"
        else:
            with tempfile.TemporaryDirectory(prefix="export-", dir=base) as tmp:
                stream = Path(tmp) / "terms.ndjson"
                if build:
                    _run([lake, "build", *[f"+{m}:olean" for m in modules]], root, deadline)
                with stream.open("xb") as output:
                    stream.chmod(0o600)
                    _run(
                        [lake, "env", tool, *modules, "--", *project.headlines],
                        root,
                        deadline,
                        output=output,
                    )
                ir = _load(stream, project.headlines)
                # A first Lake invocation may create a lock file. Do not alias
                # different source/configuration snapshots under the same key.
                current = _config(root)
                if (
                    any(current.get(k) != v for k, v in pins.items())
                    or set(current) - set(pins) - {"lake-manifest.json"}
                    or read_sources(root).hashes != project.hashes
                    or file_hash(tool) != tool_pin
                ):
                    raise _Failure("project or exporter changed during export")
                path, stamp = paths(current)
                checksum = Path(tmp) / "sha256"
                checksum.write_text(ir.stream_digest, encoding="ascii")
                checksum.chmod(0o600)
                stream.replace(path)
                checksum.replace(stamp)
            status = "ok"
        info.update(
            auto_export_status=status,
            evidence_tier="kernel_export",
            backend="native" if ir.native_stats else "python",
        )
        return ir, path, info
    except (
        _Failure,
        OSError,
        EOFError,
        ValueError,
        TypeError,
        KeyError,
        IndexError,
        OverflowError,
        RecursionError,
    ) as exc:
        info.update(auto_export_status=getattr(exc, "status", "failed"), message=str(exc)[:_LIMIT])
        if strict:
            raise ValueError(json.dumps(info, ensure_ascii=True)) from None
        return None, None, info
