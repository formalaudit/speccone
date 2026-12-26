"""SpecCone's local stdio MCP endpoint. No SDK, shell or network transport."""

from __future__ import annotations

import sys
from contextlib import redirect_stdout
from dataclasses import asdict
from pathlib import PurePosixPath, PureWindowsPath

from . import __version__
from ._mcp_workspace import Workspace
from .canonical import loads
from .checks import scan
from .diff import diff
from .prompt_pack import DEFAULT_BYTES, MAX_BYTES, MIN_BYTES, build_packet, compact
from .rlvr_gate import FrozenContract, RLVRSpecGate

VERSIONS = ("2025-11-25", "2025-06-18", "2025-03-26", "2024-11-05")
MODERN = "2026-07-28"
META = "io.modelcontextprotocol/"
INFO = {"name": "speccone", "version": __version__}
CAPABILITIES = {"tools": {"listChanged": False}}
MAX_REQUEST = 1 << 20
MAX_RESPONSE = 512 << 10


def _string(description, limit=4096):
    return dict(type="string", description=description, minLength=1, maxLength=limit)


def _tools(allow_auto_export):
    path = _string(
        "Project directory or regular source file, relative to the workspace or absolute."
    )
    root = _string("Fully qualified Lean theorem or lemma name.")
    code = _string("Lean 4 source text, never a filename.", 65536)
    signature = _string("Frozen theorem header, binder suffix or binder-free result type.", 16384)

    def tool(name, description, required, **properties):
        readonly = name != "speccone_scan" or not allow_auto_export
        return dict(
            name=name,
            description=description,
            annotations=dict(
                readOnlyHint=readonly,
                destructiveHint=not readonly,
                idempotentHint=readonly,
                openWorldHint=not readonly,
            ),
            inputSchema=dict(
                type="object", required=required, properties=properties, additionalProperties=False
            ),
        )

    export = (
        {
            "export": dict(
                type="string",
                enum=["auto"],
                description="Explicitly run Lake in a trusted project. May execute code and write files.",
            )
        }
        if allow_auto_export
        else {}
    )
    return [
        tool(
            "speccone_scan",
            "Audit project sources and return the Assumption Ledger, findings and limits."
            + (" Optional auto export runs trusted project code." if allow_auto_export else ""),
            ["root"],
            root=path,
            mapping=_string("JSON scope mapping path. Relative paths try the project first."),
            backend=dict(
                type="string", enum=["auto", "lean", "dafny", "verus", "software"], default="auto"
            ),
            **export,
        ),
        tool(
            "speccone_diff",
            "Compare Lean revisions for repair, disclosure, dead constructors, instance and proof drift.",
            ["before_path", "after_path"],
            before_path=path,
            after_path=path,
            root=root,
        ),
        tool(
            "speccone_cone",
            "Get a theorem audit packet with source spans, instance candidates and a frozen refutation goal.",
            ["path", "root"],
            path=path,
            root=root,
            max_bytes=dict(
                type="integer", minimum=MIN_BYTES, maximum=MAX_BYTES, default=DEFAULT_BYTES
            ),
        ),
        tool(
            "speccone_rlvr_check",
            "Score a rollout against a frozen theorem contract. Returns static policy signals only.",
            ["theorem", "signature", "code"],
            theorem=root,
            signature=signature,
            code=code,
            local_sources=dict(
                type="object",
                description="Relative .lean names mapped to source text. Main.lean is reserved.",
                additionalProperties=code,
                maxProperties=512,
            ),
        ),
        tool(
            "speccone_snippet",
            "Inspect pasted Lean and optionally compare all binders and the conclusion.",
            ["code"],
            code=_string("Pasted Lean 4 source (up to 64000 UTF-8 bytes).", 64000),
            expected_signature=_string("Expected theorem header or type."),
        ),
    ]


def _validate(value, schema, key):
    """Validate exactly the vocabulary used in the five input schemas."""
    kind = schema["type"]
    if kind == "string":
        if not isinstance(value, str) or not value.strip() or "\0" in value:
            raise ValueError(f"expected nonempty text without NUL for {key}")
        if len(value) > schema.get("maxLength", 65536) or (
            "enum" in schema and value not in schema["enum"]
        ):
            raise ValueError(f"invalid or oversized {key}")
    elif kind == "integer":
        if type(value) is not int or not schema["minimum"] <= value <= schema["maximum"]:
            raise ValueError(f"invalid {key} budget")
    elif kind == "object":
        if not isinstance(value, dict) or len(value) > schema.get("maxProperties", 512):
            raise ValueError(f"expected a bounded object for {key}")
        if not set(schema.get("required", ())) <= value.keys():
            raise ValueError("missing required tool arguments")
        for name, item in value.items():
            if "properties" in schema:
                if name not in schema["properties"]:
                    raise ValueError("unknown tool argument")
                _validate(item, schema["properties"][name], name)
            else:
                path = PurePosixPath(name)
                if (
                    path.is_absolute()
                    or PureWindowsPath(name).drive
                    or ".." in path.parts
                    or path.suffix != ".lean"
                    or "\\" in name
                    or "\0" in name
                    or path.as_posix() != name
                ):
                    raise ValueError("expected a relative .lean name in local_sources")
                _validate(item, schema["additionalProperties"], "local source")


def _scan_result(report):
    ledger = report["ledger"]
    summary = report.get("summary") or dict(
        files=report["files"],
        declarations=report["declarations"],
        roots=len(report["headlines"]),
        findings=len(report["findings"]),
        risk_score=report["risk_score"],
        ambiguous_refs=len(report["ambiguous_refs"]),
    )
    return dict(
        mode=report["mode"],
        summary=summary,
        diagnostics=report["diagnostics"],
        findings=report["findings"],
        ledger={
            key: ledger[key]
            for key in ("schema", "snapshot_id", "row_digest", "release_enabled", "rows")
        },
        **({"auto_export": report["auto_export"]} if "auto_export" in report else {}),
    )


def _scan(workspace, root, *, backend="auto", mapping=None, export=None):
    if export is not None:
        # Reachable only via the opt-in schema. A subprocess cannot inherit our file jail.
        if export != "auto" or workspace.base is not None or backend not in ("auto", "lean"):
            raise ValueError("automatic export needs a trusted unjailed Lean directory")
        source = workspace.resolve(root)
        if not source.is_dir():
            raise ValueError("auto export requires a trusted directory")
        if mapping is not None:
            mapping = workspace.resolve(str(source / mapping))
            if mapping.suffix != ".json" or not mapping.is_file():
                raise ValueError("expected a JSON mapping file")
        return _scan_result(scan(source, mapping=mapping, export="auto"))
    with workspace.project(root, backend=backend, mapping=mapping) as source:
        if backend != "lean":
            from .backends.software_bridge import unified_ledger as bridge

            ledger = (
                bridge.scan_if_software(source)
                if backend == "auto"
                else bridge.scan(source, backend=backend)
            )
            if ledger is not None:
                if mapping:
                    raise ValueError("mapping requires the Lean backend")
                return _scan_result(dict(ledger, ledger=ledger))
        return _scan_result(scan(source, mapping=source / "speccone.json" if mapping else None))


def _compare(workspace, before_path, after_path, root=None):
    with (
        workspace.project(before_path, companions=True) as before,
        workspace.project(after_path, companions=True) as after,
    ):
        result = diff(before, after)
    if root is not None:
        result["changes"] = [c for c in result["changes"] if c["root"] == root]
        if not result["changes"]:
            raise ValueError("unknown diff root")
    return result


def _snippet(code, expected_signature=None):
    from .web.engine_bridge import check_single_snippet

    result = check_single_snippet(code, expected_signature)
    return {k: result[k] for k in ("summary", "signature", "findings")}


def _rollout(theorem, signature, code, local_sources=None):
    gate = RLVRSpecGate()
    d = gate.score_rollout(code, FrozenContract(theorem, signature), local_sources=local_sources)
    return dict(
        asdict(d), codes=d.codes, reward_adjustment=d.reward - d.base_reward, mode=gate.mode
    )


def _bounded(data):
    """Preserve whole evidence records. A partial ledger cannot masquerade as a complete one."""
    groups = [(data, k) for k in ("diagnostics", "findings", "changes") if k in data]
    if "ledger" in data:
        groups.append((data["ledger"], "rows"))
    if not groups or data.get("schema") == "speccone.prompt-pack/1":
        return data
    # Budget each row once. Keep headroom for omitted counts and digest labels.
    records = [owner[key] for owner, key in groups]
    for owner, key in groups:
        owner[key] = []
    remaining = MAX_BYTES - len(compact(data).encode()) - 256
    if remaining < 0:
        raise ValueError("result too large, select a smaller source or named root")
    omitted = {}
    for (owner, key), items in zip(groups, records, strict=True):
        for i, item in enumerate(items):
            size = len(compact(item).encode()) + 1
            if size > remaining:
                omitted[key] = len(items) - i
                if key == "rows":
                    owner["full_row_digest"] = owner.pop("row_digest")
                break
            remaining -= size
            owner[key].append(item)
    if omitted:
        data.update(truncated=True, omitted=omitted)
    return data


class Server:
    def __init__(self, workspace_root=None, allow_auto_export=False):
        self.workspace = Workspace(workspace_root)
        self.allow_auto_export = allow_auto_export and workspace_root is None
        self.tools = {t["name"]: t for t in _tools(self.allow_auto_export)}
        self.version = None

    def call(self, name, args):
        if not isinstance(name, str) or name not in self.tools:
            raise ValueError("unknown tool")
        if (
            name == "speccone_scan"
            and isinstance(args, dict)
            and "export" in args
            and not self.allow_auto_export
        ):
            raise ValueError(
                "auto export disabled, requires --allow-auto-export without --workspace-root"
            )
        _validate(args, self.tools[name]["inputSchema"], "arguments")
        if name == "speccone_scan":
            data = _scan(self.workspace, **args)
        elif name == "speccone_diff":
            data = _compare(self.workspace, **args)
        elif name == "speccone_cone":
            with self.workspace.project(args["path"], companions=True) as path:
                data = build_packet(
                    path, args["root"], max_bytes=args.get("max_bytes", DEFAULT_BYTES)
                )
        elif name == "speccone_rlvr_check":
            data = _rollout(**args)
        else:
            data = _snippet(**args)
        data = _bounded(data)
        return dict(
            content=[dict(type="text", text=compact(data))], structuredContent=data, isError=False
        )

    def handle(self, request):
        if (
            not isinstance(request, dict)
            or request.get("jsonrpc") != "2.0"
            or not isinstance(request.get("method"), str)
        ):
            return _error(None, -32600, "Invalid Request")
        # A notification must neither produce a reply nor trigger a tool. The
        # initialized notification needs no state beyond the negotiated version.
        if "id" not in request:
            return None
        ident, method = request["id"], request["method"]
        if (
            type(ident) not in (int, str)
            or len(str(ident).encode()) > 1024
            or "result" in request
            or "error" in request
            or not method
        ):
            return _error(None, -32600, "Invalid Request")
        params = request.get("params", {})
        if not isinstance(params, dict) or not isinstance(params.get("_meta", {}), dict):
            return _error(ident, -32602, "Invalid params")
        meta = params.get("_meta", {})
        modern = META + "protocolVersion" in meta
        if modern:
            version = meta[META + "protocolVersion"]
            if version != MODERN:
                if not isinstance(version, str) or len(version) > 64:
                    return _error(ident, -32602, "Invalid protocol version")
                return _error(
                    ident,
                    -32022,
                    "Unsupported protocol version",
                    dict(requested=version, supported=[MODERN]),
                )
            if not isinstance(meta.get(META + "clientCapabilities"), dict):
                return _error(ident, -32602, "Missing client capabilities")
        try:
            if method == "initialize" and not modern:
                wanted = params.get("protocolVersion", VERSIONS[0])
                if (
                    not isinstance(wanted, str)
                    or not isinstance(params.get("capabilities", {}), dict)
                    or not isinstance(params.get("clientInfo", {}), dict)
                ):
                    raise ValueError("invalid initialization parameters")
                self.version = wanted if wanted in VERSIONS else VERSIONS[0]
                result = dict(
                    protocolVersion=self.version, capabilities=CAPABILITIES, serverInfo=INFO
                )
            elif method == "server/discover" and modern:
                result = dict(supportedVersions=[MODERN], capabilities=CAPABILITIES)
            elif method == "ping":
                result = {}
            elif method not in ("tools/list", "tools/call"):
                return _error(ident, -32601, "Method not found")
            elif not (modern or self.version):
                return _error(ident, -32600, "Initialize before requesting tools")
            elif method == "tools/list":
                if "cursor" in params:
                    raise ValueError("no more pages")
                result = dict(tools=list(self.tools.values()))
            else:
                if set(params) - {"name", "arguments", "_meta"}:
                    raise ValueError("unknown tools/call parameter")
                result = self.call(params.get("name"), params.get("arguments", {}))
            if modern:
                result.update(resultType="complete", _meta={META + "serverInfo": INFO})
            return dict(jsonrpc="2.0", id=ident, result=result)
        except (OSError, UnicodeError):
            return _error(ident, -32602, "Unavailable path or invalid UTF-8 project")
        except ValueError as exc:
            return _error(ident, -32602, str(exc)[:300] or "Invalid params")
        except Exception as exc:
            # Do not reflect internal paths, tracebacks or repository data to the client.
            print(f"SpecCone tool failure ({type(exc).__name__})", file=sys.stderr)
            return _error(ident, -32603, "Internal error")


def _error(ident, code, message, data=None):
    error = dict(code=code, message=message)
    if data is not None:
        error["data"] = data
    return dict(jsonrpc="2.0", id=ident, error=error)


def serve(workspace_root=None, allow_auto_export=False, *, reader=None, writer=None):
    """Read one bounded UTF-8 JSON-RPC message per line. EOF ends the session."""
    server = Server(workspace_root, allow_auto_export)
    reader = reader if reader is not None else sys.stdin.buffer
    writer = writer if writer is not None else sys.stdout.buffer
    with redirect_stdout(sys.stderr):
        while line := reader.readline(MAX_REQUEST + 1):
            if len(line) > MAX_REQUEST:
                while line and not line.endswith(b"\n"):
                    line = reader.readline(MAX_REQUEST + 1)
                response = _error(None, -32600, "Request exceeds byte limit")
            else:
                try:
                    request = loads(line.decode("utf-8"))
                except (ValueError, RecursionError, OverflowError):
                    response = _error(None, -32700, "Parse error")
                else:
                    response = server.handle(request)
            if response is None:
                continue
            frame = compact(response).encode() + b"\n"
            if len(frame) > MAX_RESPONSE:
                frame = (
                    compact(_error(response["id"], -32603, "Response exceeds byte limit")).encode()
                    + b"\n"
                )
            try:
                writer.write(frame)
                writer.flush()
            except BrokenPipeError:
                break
    return 0
