"""Loopback-only preview for speccone web. Python standard library only."""

from __future__ import annotations

import argparse
import asyncio
import base64
import hashlib
import io
import json
import os
import socket
import tempfile
import time
import zipfile
from http.server import BaseHTTPRequestHandler, HTTPServer
from pathlib import Path

os.environ["OMP_NUM_THREADS"] = "1"
if __package__:
    from . import service
    from . import ui_renderer as ui
else:
    import service
    import ui_renderer as ui


def _hash(text):
    return "'sha256-" + base64.b64encode(hashlib.sha256(text.encode()).digest()).decode() + "'"


CSP = (
    f"default-src 'none'; script-src {_hash(ui.JS)}; style-src {_hash(ui.CSS)}; "
    "connect-src 'self'; img-src data:; base-uri 'none'; frame-ancestors 'none'; form-action 'none'"
)


class Handler(BaseHTTPRequestHandler):
    server_version = "SpecCone"
    sys_version = ""
    timeout = 3

    def log_message(self, *args):
        pass

    def send_error(self, code, message=None, explain=None):
        self._reply(code, service.encode({"error": "Unsupported or invalid request."}))

    def _reply(self, status, payload, mime="application/json"):
        self.close_connection = True
        self.send_response(status)
        self.send_header("Content-Type", mime + "; charset=utf-8")
        self.send_header("Content-Length", str(len(payload)))
        self.send_header("Content-Security-Policy", CSP)
        self.send_header("X-Frame-Options", "DENY")
        self.send_header("Connection", "close")
        for name, value in service.HEADERS.items():
            self.send_header(name, value)
        self.end_headers()
        if self.command != "HEAD":
            self.wfile.write(payload)

    def _headers(self):
        headers = {}
        for name, value in self.headers.items():
            key = name.lower()
            if key in headers and key in {
                "host",
                "content-length",
                "content-type",
                "origin",
                "sec-fetch-site",
            }:
                raise service.WebError("Duplicate header.")
            headers[key] = value
        port = self.server.server_port
        if headers.get("host") not in {f"localhost:{port}", f"127.0.0.1:{port}"}:
            raise service.WebError("Loopback host required.", 403)
        return headers

    def do_GET(self):
        try:
            self._headers()
            if self.path == "/":
                self._reply(200, self.server.page, "text/html")
            else:
                self._reply(200, service.public_get(self.path))
        except service.WebError as exc:
            self._reply(*service.error(exc))

    do_HEAD = do_GET

    def do_POST(self):
        end = time.monotonic() + service.safe.TIMEOUT
        try:
            size = service.validate_request(self.path, self._headers())
            body = bytearray()
            while len(body) < size:
                self.connection.settimeout(min(service.safe.remaining(end), 4))
                chunk = self.rfile.read1(min(size - len(body), 65536))
                if not chunk:
                    raise service.WebError("Incomplete request.")
                body.extend(chunk)
            self.connection.settimeout(3)
            self._reply(*asyncio.run(service.runner.run(self.path, bytes(body), end)))
        except service.WebError as exc:
            self._reply(*service.error(exc))
        except socket.timeout:
            self.send_error(408)


class Preview(HTTPServer):
    def handle_error(self, request, client_address):
        # Do not log user requests on connection resets.
        pass

    def server_close(self):
        service.runner.close()
        super().server_close()


def self_check():
    """Exercise every route with shipped data, without binding a socket or starting a worker."""
    demo = service.engine.demo
    health = json.loads(service.public_get("/healthz"))
    data = json.loads(service.public_get("/api/showcase"))
    names = [v["id"] for v in data["versions"]]
    page = ui.page(data["html"])
    changes = [data[k]["changes"][0]["change"] for k in ("repair", "disclosure", "trap")]
    if (
        health["status"] != "ok"
        or names != list(demo.VERSIONS)
        or len(names) != 4
        or len(ui.TABS) != 4
        or not all(title in page for title in ui.TABS)
        or changes != ["constructor_repair", "disclosure_narrowed", "dead_constructor_unlinked"]
        or any(c["change"] == "constructor_repair" for c in data["trap"]["changes"])
        or any(v["ledger"]["rows"][0]["outcome"] != "REVIEW" for v in data["versions"])
    ):
        raise ValueError("showcase self-check failed")

    archives = {}
    with tempfile.TemporaryDirectory() as tmp:
        demo.unpack(tmp)
        for name in names:
            buf = io.BytesIO()
            with zipfile.ZipFile(buf, "w") as archive:
                for file in sorted((Path(tmp) / name).iterdir()):
                    archive.writestr(f"project/{file.name}", file.read_bytes())
            archives[name] = buf.getvalue()

    def offline(url, ref, *, end):
        service.safe.validate_github_url(url, ref)
        return service.safe.extract_archive(archives[ref], end=end, github=True)

    url = "https://github.com/example/project"
    first = archives[names[0]]
    requests = {
        "/api/audit": {"url": url, "ref": names[0]},
        "/api/diff": {"before_url": url, "before_ref": names[0], "after_ref": names[1]},
        "/api/snippet": {"lean_code": "theorem t : True := by sorry"},
        "/api/upload": bytes(4) + archives[names[2]],
        "/api/diff-upload": len(first).to_bytes(4, "big") + first + archives[names[3]],
    }
    if requests.keys() != service.ROUTES.keys():
        raise ValueError("missing route check")
    results = {}
    end = time.monotonic() + service.safe.TIMEOUT
    for route, payload in requests.items():
        binary = isinstance(payload, bytes)
        body = payload if binary else service.encode(payload)
        headers = {
            "content-type": "application/octet-stream" if binary else "application/json",
            "content-length": str(len(body)),
        }
        service.validate_request(route, headers)
        result = service.dispatch(route, body, end, fetch=offline)
        if not result["html"] or len(service.encode(result)) > service.engine.MAX_RESULT:
            raise ValueError(f"invalid route output for {route}")
        results[route] = result
    if (
        results["/api/audit"]["summary"]["status"] != "P0_SIGNAL"
        or results["/api/diff"]["diff"]["changes"][0]["change"] != changes[0]
        or results["/api/snippet"]["summary"]["status"] != "TRUST_BLOCK"
        or results["/api/upload"]["ledger"]["rows"][0]["declared_scope"] != "reduction"
        or results["/api/diff-upload"]["diff"]["changes"][0]["change"] != changes[2]
    ):
        raise ValueError("route self-check failed")
    return dict(
        status="ok",
        tabs=list(ui.TABS),
        versions=names,
        changes=changes,
        routes=["/", "/healthz", "/api/showcase", *requests],
    )


def make_server(port=7860, *, host="127.0.0.1"):
    if host != "127.0.0.1":
        raise ValueError("loopback host required")
    page = ui.page(service.engine.run_builtin_showcase()["html"]).encode()
    server = Preview((host, port), Handler)
    server.page = page
    return server


def serve(port=7860, *, host="127.0.0.1"):
    with make_server(port, host=host) as server:
        print(f"SpecCone · http://127.0.0.1:{server.server_port}/", flush=True)
        try:
            server.serve_forever()
        except KeyboardInterrupt:
            pass
    return 0


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--port", type=int, default=7860)
    cli.add_argument("--check", action="store_true", help="run the offline route checks and exit")
    args = cli.parse_args()
    if args.check:
        print(json.dumps(self_check()))
        return 0
    return serve(args.port)


if __name__ == "__main__":
    raise SystemExit(main())
