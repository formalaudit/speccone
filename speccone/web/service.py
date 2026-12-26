"""Shared wire protocol and serial, killable static analysis worker."""

from __future__ import annotations

import asyncio
import atexit
import json
import multiprocessing
import os
import re
import signal
import sys
import tempfile
from contextlib import ExitStack
from pathlib import Path

os.environ["OMP_NUM_THREADS"] = "1"
if __package__:
    from . import engine_bridge as engine
    from . import safe_fetch as safe
else:
    import engine_bridge as engine
    import safe_fetch as safe

WebError = safe.WebError
ROUTES = {
    "/api/audit": {"url", "ref", "tex_text"},
    "/api/diff": {"before_url", "before_ref", "after_url", "after_ref"},
    "/api/snippet": {"lean_code", "expected_signature"},
    "/api/upload": set(),
    "/api/diff-upload": set(),
}
MAX_JSON = 256_000
MAX_UPLOAD = safe.MAX_ARCHIVE_BYTES + engine.MAX_TEX + 4
HEADERS = {
    "Cache-Control": "no-store, private",
    "X-Content-Type-Options": "nosniff",
    "Referrer-Policy": "no-referrer",
    "Permissions-Policy": "camera=(), microphone=(), geolocation=()",
}


def encode(value):
    return json.dumps(value, ensure_ascii=False, separators=(",", ":"), allow_nan=False).encode()


def error(exc):
    return exc.status, encode({"error": str(exc)})


def validate_request(route, headers):
    if route not in ROUTES:
        raise WebError("No such endpoint.", 404)
    origin = headers.get("origin")
    host = headers.get("host")
    if (origin and origin not in (f"http://{host}", f"https://{host}")) or (
        headers.get("sec-fetch-site", "none") not in ("none", "same-origin")
    ):
        raise WebError("Cross-origin requests are disabled.", 403)
    if "transfer-encoding" in headers or "content-encoding" in headers:
        raise WebError("Encoded or chunked request bodies are disabled.")
    length = headers.get("content-length", "")
    if not re.fullmatch("[0-9]{1,10}", length):
        raise WebError("A single Content-Length is required.", 411)
    size = int(length)
    upload = route in {"/api/upload", "/api/diff-upload"}
    cap = safe.MAX_ARCHIVE_BYTES + 4 if route == "/api/diff-upload" else MAX_UPLOAD
    if size > (cap if upload else MAX_JSON):
        raise WebError("Request exceeds the size limit.", 413)
    kind = "application/octet-stream" if upload else "application/json"
    if headers.get("content-type", "").split(";")[0].strip().lower() != kind:
        raise WebError("Invalid request content type.", 415)
    return size


def _unique(pairs):
    values = dict(pairs)
    if len(values) != len(pairs):
        raise WebError("Duplicate request field.")
    return values


def dispatch(route, body, end, *, fetch=None):
    """Only the fixed routes below can reach the engine. No client-selected local paths."""
    if route not in ROUTES:
        raise WebError("No such endpoint.", 404)
    if fetch is None:
        fetch = safe.fetch_github_repo
    safe.remaining(end)
    if route == "/api/diff-upload":
        split = int.from_bytes(body[:4], "big") + 4
        if not 4 < split < len(body) <= safe.MAX_ARCHIVE_BYTES + 4:
            raise WebError("Choose two archives, up to 25 MB combined.", 413)
        with safe.extract_archive(body[4:split], end=end) as before:
            with safe.extract_archive(body[split:], end=end) as after:
                return engine._comparison(before, after)
    if route == "/api/upload":
        if len(body) < 4 or len(body) > MAX_UPLOAD:
            raise WebError("Invalid archive upload.", 413)
        n = int.from_bytes(body[:4], "big")
        if n > engine.MAX_TEX or n + 4 >= len(body):
            raise WebError("Invalid companion TeX size.", 413)
        paper = body[4 : n + 4].decode("utf-8")
        with safe.extract_archive(body[n + 4 :], end=end) as path:
            return engine._result(engine._read(path, paper))
    if len(body) > MAX_JSON:
        raise WebError("Too much text for one request.", 413)
    data = json.loads(body.decode("utf-8"), object_pairs_hook=_unique)
    if (
        type(data) is not dict
        or set(data) - ROUTES[route]
        or any(not isinstance(v, str) for v in data.values())
    ):
        raise WebError("Expected a JSON object with the listed text fields only.")
    if route == "/api/snippet":
        return engine.check_single_snippet(
            data.get("lean_code", ""), data.get("expected_signature")
        )
    if route == "/api/audit":
        paper = engine._text(data.get("tex_text", ""), engine.MAX_TEX)
        with fetch(data.get("url"), data.get("ref"), end=end) as path:
            return engine._result(engine._read(path, paper))
    first = (data.get("before_url"), data.get("before_ref"))
    second = (data.get("after_url") or first[0], data.get("after_ref"))
    # Reject a malformed second revision before making even the first request.
    if safe.validate_github_url(*first) == safe.validate_github_url(*second):
        raise WebError("Choose two different repository revisions.")
    with ExitStack() as stack:
        a, b = [stack.enter_context(fetch(*pair, end=end)) for pair in (first, second)]
        return engine._comparison(a, b)


def process(route, body, end):
    try:
        result = dispatch(route, body, end)
        payload = encode(result)
        if len(payload) > engine.MAX_RESULT:
            raise WebError("Result exceeds 8 MB. Please scan a smaller project.", 413)
        safe.remaining(end)
        return 200, payload
    except WebError as exc:
        return error(exc)
    except (ValueError, TypeError, RecursionError, UnicodeError, OverflowError):
        return error(WebError("Malformed text or JSON. Use UTF-8 and check the input."))
    except Exception:
        # Never disclose a URL, filesystem path, stack trace or source fragment.
        return error(WebError("The project could not be analyzed. Try a smaller input.", 422))


def _worker(pipe):
    """One trusted Python target. Never import from, chdir into or execute an input."""
    signal.signal(signal.SIGINT, signal.SIG_IGN)  # Parent owns shutdown and cleanup.
    if sys.platform.startswith("linux"):
        import resource

        limit = 768 * 1024 * 1024
        hard = resource.getrlimit(resource.RLIMIT_AS)[1]
        if hard != resource.RLIM_INFINITY:
            limit = min(limit, hard)
        resource.setrlimit(resource.RLIMIT_AS, (limit, limit))
    while True:
        try:
            folder, route, end = json.loads(pipe.recv_bytes(8192))
        except EOFError:
            return
        # The parent owns the scratch tree so it can clean up even after SIGKILL.
        tempfile.tempdir = folder
        root = Path(folder)
        status, payload = process(route, (root / "input").read_bytes(), end)
        (root / "output").write_bytes(payload)
        del payload
        tempfile.tempdir = None
        pipe.send_bytes(str(status).encode("ascii"))


class SerialRunner:
    """Bound DNS, TLS, decompression and parser work by one parent wall clock."""

    def __init__(self):
        self.child = self.pipe = None
        self.busy = False

    def close(self):
        if self.pipe:
            self.pipe.close()
            self.pipe = None
        if self.child:
            if self.child.is_alive():
                self.child.kill()
            self.child.join(timeout=0.2)
            self.child.close()
            self.child = None

    def start(self):
        if self.child and self.child.is_alive():
            return
        self.close()
        context = multiprocessing.get_context("spawn")
        self.pipe, peer = context.Pipe()
        self.child = context.Process(target=_worker, args=(peer,), daemon=True)
        self.child.start()
        peer.close()

    async def run(self, route, body, end):
        if self.busy:
            return error(WebError("Another audit is running. Try again shortly.", 429))
        self.busy = True
        try:
            with tempfile.TemporaryDirectory(prefix="sc-job-") as folder:
                done = False
                try:
                    safe.remaining(end)
                    self.start()
                    root = Path(folder)
                    (root / "input").write_bytes(body)
                    self.pipe.send_bytes(encode([folder, route, end]))
                    while not self.pipe.poll():
                        await asyncio.sleep(min(0.01, safe.remaining(end)))
                    status = int(self.pipe.recv_bytes(4))
                    data = (root / "output").read_bytes()
                    safe.remaining(end)
                    done = True
                    return status, data
                finally:
                    if not done:
                        self.close()
        except WebError as exc:
            return error(exc)
        except (OSError, EOFError, MemoryError):
            return error(
                WebError("Worker stopped at its resource limit. Try a smaller project.", 503)
            )
        finally:
            self.busy = False


runner = SerialRunner()
atexit.register(runner.close)


def public_get(path):
    if path == "/api/showcase":
        return encode(engine.run_builtin_showcase())
    if path == "/healthz":
        return encode({"status": "ok", "mode": "static"})
    raise WebError("Not found.", 404)
