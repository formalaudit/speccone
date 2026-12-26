"""Console reports and a separate newline-framed stdio endpoint."""

from __future__ import annotations

import argparse
import json
import sys
import tarfile
from pathlib import Path

from . import __version__
from .checks import scan
from .sarif import sarif


def _rollout(args):
    from dataclasses import asdict

    from .parser import excluded_path
    from .rlvr_gate import FrozenContract, RLVRSpecGate

    gate = RLVRSpecGate(args.mode)
    contract = FrozenContract(args.theorem, args.signature, uniform=args.uniform)
    if args.code is not None:
        code = args.code
    elif args.source in (None, "-"):
        # The process locale can enable surrogateescape on stdin. Parse
        # piped bytes with the same strict decoder and limit as a file.
        if hasattr(sys.stdin, "buffer"):
            from io import TextIOWrapper

            stream = TextIOWrapper(sys.stdin.buffer, encoding="utf-8-sig", newline="")
            try:
                code = stream.read(gate.max_chars + 1)
            finally:
                stream.detach()
        else:
            code = sys.stdin.read(gate.max_chars + 1)
    else:
        path = Path(args.source)
        if excluded_path(path) or not path.is_file():
            raise ValueError("expected a regular Lean source file")
        with path.open(encoding="utf-8-sig", newline="") as stream:
            code = stream.read(gate.max_chars + 1)
    result = gate.score_rollout(code, contract, args.base_reward)
    return dict(asdict(result), codes=result.codes, mode=gate.mode)


def _software_report(args):
    from .backends.software_bridge import unified_ledger as bridge

    if args.backend == "auto":
        ledger = bridge.scan_if_software(args.repo)
        if ledger is None:
            return None
    else:
        ledger = bridge.scan(args.repo, backend=args.backend)
    if any((args.tex, args.export, args.roots, args.mapping, args.cone_out, args.full_cone)):
        raise ValueError("companion, export, root and cone options require --backend lean")
    if args.format == "ledger":
        return ledger
    if args.format == "sarif":
        return bridge.to_sarif(ledger)
    if args.format == "html":
        return bridge.to_html(ledger)
    if args.format != "json":
        raise ValueError("the software bridge supports json, ledger, sarif and html")
    return dict(
        mode=ledger["mode"],
        ledger=ledger,
        files=ledger["summary"]["files"],
        declarations=ledger["summary"]["declarations"],
        findings=ledger["findings"],
        diagnostics=ledger["diagnostics"],
        summary=ledger["summary"],
    )


def markdown(report):
    from . import adapters

    out = [
        "# SpecCone · Lean 4 specification audit",
        "",
        ("Export observed" if report["evidence"]["export"] else "No export · source bodies only")
        + (" · paper supplied" if report["evidence"]["paper"] else " · no TeX supplied")
        + " · no independent replay",
        adapters.markdown(report["ledger"]),
        "",
        (
            f"**Review priority {report['risk_score']}/100** · {report['mode']} · "
            f"{report['files']} files · {report['declarations']} declarations · "
            f"{len(report['headlines'])} exports"
        ),
        "",
        "A score ranks review work. No score certifies correctness or paper coverage.",
        "",
    ]
    if report["diagnostics"] or report["ambiguous_refs"]:
        out.extend(
            [
                "## Limits",
                "",
                *("- " + m for m in report["diagnostics"]),
                f"- {len(report['ambiguous_refs'])} ambiguous source references",
                "",
            ]
        )
    for level in ("error", "warning", "note"):
        entries = [f for f in report["findings"] if f["severity"] == level]
        if entries:
            out.extend(["## " + level.capitalize() + "s", ""])
            for f in entries:
                out.append(
                    f"- **{f['rule']}** {f['file']}:{f['line']}  {f['declaration']} — {f['message']}"
                )
            out.append("")
    if report["coverage"]:
        out.extend(["## Paper claim candidates", ""])
        for c in report["coverage"]:
            names = ", ".join(c["candidates"]) or "—"
            out.append(
                f"- {c['id']} (lines {c['start_line']}–{c['end_line']}) {c['status']} · {names}"
            )
    out.extend(["", "## Exports", ""])
    for n, info in report["headlines"].items():
        ratio = info["grounding"]["expanded"]["canonical_fraction_of_classified"]
        out.append(
            f"- {n} · {info['file']}:{info['line']} · "
            f"{info['semantic_size']} statement declarations · "
            f"canonical fraction among classified names {ratio if ratio is not None else 'unknown'}"
        )
        if k := info.get("kernel"):
            out.append(f"  - Export {k['status']} · axioms {', '.join(k.get('axioms', [])) or '—'}")
    return "\n".join(out) + "\n"


def main(argv=None):
    parser = argparse.ArgumentParser(prog="speccone")
    parser.add_argument("--version", action="version", version=__version__)
    commands = parser.add_subparsers(required=True, dest="command")
    commands.add_parser("build-native", help="build the optional C++17 reader locally")
    mcp = commands.add_parser(
        "mcp", allow_abbrev=False, help="serve local audit tools over MCP stdio"
    )
    mcp.add_argument(
        "--workspace-root", type=Path, help="confine reads to this directory and disable execution"
    )
    mcp.add_argument(
        "--allow-auto-export",
        action="store_true",
        help="allow explicit Lake execution in trusted projects only (disabled in a workspace jail)",
    )
    packet = commands.add_parser(
        "prompt-pack", allow_abbrev=False, help="build a compact Lean audit packet"
    )
    packet.add_argument("path", type=Path)
    packet.add_argument("--root", required=True, help="fully qualified theorem or lemma")
    packet.add_argument(
        "--mapping", type=Path, help="scope mapping (default: project speccone.json if present)"
    )
    packet.add_argument(
        "--tex", type=Path, help="claim document (default: paper/main.tex if present)"
    )
    packet.add_argument("--claim", help="additional claim text to compare with the Lean statement")
    packet.add_argument("--format", choices=("json", "md", "markdown"), default="json")
    packet.add_argument(
        "--max-bytes", type=int, default=32768, help="UTF-8 output budget (default: 32768)"
    )
    sub = commands.add_parser(
        "scan", allow_abbrev=False, help="scan a directory, source file or Lean tar archive"
    )
    sub.add_argument("repo")
    sub.add_argument(
        "--backend",
        choices=("auto", "lean", "dafny", "verus", "software"),
        default="auto",
        help="auto uses the full Lean engine unless Dafny or Verus sources are present",
    )
    sub.add_argument("--tex", help="companion TeX file")
    sub.add_argument(
        "--export", help="3.1.0 NDJSON[.gz] or 'auto' to execute Lake in a TRUSTED project"
    )
    sub.add_argument(
        "--export-timeout", type=float, metavar="SECS", help="Lake/export deadline (default 120)"
    )
    sub.add_argument(
        "--export-cache", type=Path, metavar="DIR", help="private automatic export cache"
    )
    sub.add_argument("--lean4export-bin", metavar="PATH", help="trusted exporter executable")
    sub.add_argument(
        "--strict-export", action="store_true", help="fail if automatic export is unavailable"
    )
    sub.add_argument(
        "--root",
        dest="roots",
        action="append",
        help="select a fully qualified theorem (repeatable)",
    )
    sub.add_argument("--mapping", help="scope mapping with exact document anchors")
    sub.add_argument(
        "--format",
        choices=["json", "ledger", "md", "sarif", "html", "palomar", "formalization.yaml"],
        default="json",
    )
    sub.add_argument("--cone-out", help="directory for per-root dossiers")
    sub.add_argument(
        "--full-cone", action="store_true", help="include reachable project proof bodies"
    )
    evaluation = commands.add_parser("eval", help="evaluate frozen revision pairs")
    pairs = evaluation.add_subparsers(required=True).add_parser("pairs")
    pairs.add_argument("manifest", type=Path)
    pairs.add_argument("--split", choices=("train", "dev", "holdout"), default="holdout")
    for key in ("labels", "predictions", "budget"):
        pairs.add_argument("--" + key, type=Path, required=True)
    gate = commands.add_parser("scope", help="review a named admission predicate against a claim")
    gate.add_argument("repo")
    gate.add_argument("--root", required=True)
    gate.add_argument("--tex", type=Path)
    gate.add_argument("--coverage", type=Path)
    patch = commands.add_parser(
        "manifest", help="write a checked v0.4 manifest with an added alignment to stdout"
    )
    patch.add_argument("repo")
    patch.add_argument("--manifest", type=Path, required=True)
    patch.add_argument("--schema", type=Path, required=True)
    patch.add_argument("--mapping")
    replay_cmd = commands.add_parser(
        "replay", help="check a proof payload against a separately frozen target"
    )
    replay_cmd.add_argument("bundle", type=Path)
    replay_cmd.add_argument("--target", type=Path, required=True)
    preflight = commands.add_parser(
        "preflight", help="inspect a captured checker report without granting trust"
    )
    preflight.add_argument("repo")
    preflight.add_argument("--receipt", type=Path, required=True)
    preflight.add_argument("--root", dest="roots", action="append")
    preflight.add_argument("--commit")
    preflight.add_argument("--export", type=Path)
    demo_cmd = commands.add_parser("demo", help="compare four offline synthetic snapshots")
    demo_cmd.add_argument("--json", action="store_true")
    gate_cmd = commands.add_parser("rlvr-check", help="score one Lean rollout and emit JSON")
    source = gate_cmd.add_mutually_exclusive_group()
    source.add_argument("source", nargs="?", help="Lean file, or - for stdin (default)")
    source.add_argument("--code", "--snippet", help="inline Lean source")
    gate_cmd.add_argument("--theorem", "--theorem-name", help="expected public theorem name")
    gate_cmd.add_argument("--signature", "--expected-signature", help="frozen header or type")
    gate_cmd.add_argument("--uniform", action="store_true", help="expect a shared witness")
    gate_cmd.add_argument("--mode", choices=("strict", "shaping"), default="strict")
    gate_cmd.add_argument("--base-reward", type=float, default=1.0)
    gate_cmd.add_argument("--json", action="store_true", help="JSON is the default output")
    web = commands.add_parser("web", help="preview the static auditor on 127.0.0.1")
    web.add_argument("--host", choices=("127.0.0.1",), default="127.0.0.1")
    web.add_argument("--port", type=int, default=7860, help="loopback port (default: 7860)")
    web.add_argument("--check", action="store_true", help="check all routes offline and exit")
    pr = commands.add_parser("pr-diff", help="report new Lean risks in a pull request")
    pr.add_argument("base_path", type=Path)
    pr.add_argument("head_path", type=Path)
    pr.add_argument(
        "--max-findings", type=int, default=3, help="maximum displayed items (default: 3)"
    )
    pr.add_argument("--format", choices=("markdown", "json"), default="markdown")
    pr.add_argument(
        "--targets",
        nargs="+",
        action="extend",
        metavar="THEOREM",
        help="fully qualified Lean names, separated by spaces or commas",
    )
    pr.add_argument(
        "--fail-on-new-p0",
        action="store_true",
        help="exit 1 on any new P0 signal, including undisplayed items",
    )
    diff_cmd = commands.add_parser("diff", help="compare sources, disclosures and producer use")
    diff_cmd.add_argument("before")
    diff_cmd.add_argument("after")
    diff_cmd.add_argument("--json", action="store_true")
    diff_cmd.add_argument("--renames", type=Path, help="reviewer-supplied JSON old-to-new root map")
    for prefix in ("old", "new"):
        for suffix in ("export", "map", "tex"):
            diff_cmd.add_argument("--" + prefix + "-" + suffix)
    policy = commands.add_parser(
        "policy", help="fail on explicit trust blocks or on incomplete review"
    )
    policy.add_argument("ledger", type=Path)
    policy.add_argument("--require-reviewed", action="store_true")
    trace_cmd = commands.add_parser("trace", help="trace proof arguments from one export")
    trace_cmd.add_argument("export")
    trace_cmd.add_argument("root")
    trace_cmd.add_argument(
        "--repo", help="bound cross-call expansion to these project declarations"
    )
    trace_cmd.add_argument("--backend", choices=("auto", "native", "python"))
    trace_cmd.add_argument("--explain-edges", action="store_true")
    trace_cmd.add_argument("--budget", type=int, default=60000)
    finite = commands.add_parser("uniform", help="solve or check a finite strategy table")
    finite.add_argument("problem", type=Path)
    finite.add_argument("--verify", type=Path)
    args = parser.parse_args(argv)
    if (
        args.command == "scan"
        and args.export != "auto"
        and (
            args.strict_export
            or args.export_timeout is not None
            or args.export_cache is not None
            or args.lean4export_bin is not None
        )
    ):
        parser.error("automatic export options require --export auto")
    try:
        from .canonical import digest, loads

        if args.command == "pr-diff":
            from .pr_diff import pr_diff, render

            result = pr_diff(
                args.base_path, args.head_path, targets=args.targets, max_findings=args.max_findings
            )
            if args.format == "json":
                print(json.dumps(result, ensure_ascii=False, sort_keys=True, indent=2))
            else:
                print(render(result))
            return int(args.fail_on_new_p0 and result["new_p0"] > 0)
        if args.command == "mcp":
            from .mcp_server import serve

            return serve(args.workspace_root, args.allow_auto_export)
        if args.command == "prompt-pack":
            from .prompt_pack import build_packet, compact
            from .prompt_pack import markdown as render_packet

            packet = build_packet(
                args.path,
                args.root,
                mapping=args.mapping,
                tex=args.tex,
                claim=args.claim,
                max_bytes=args.max_bytes,
                format=args.format,
            )
            output = compact(packet) if args.format == "json" else render_packet(packet)
            if hasattr(sys.stdout, "buffer"):
                sys.stdout.buffer.write(output.encode("utf-8") + b"\n")
            else:
                print(output)
            return 0
        if args.command == "build-native":
            from .native import build

            print(build())
            return 0
        if args.command == "web":
            from .web.local_server import self_check, serve

            if not 0 <= args.port <= 65535:
                parser.error("port must be between 0 and 65535")
            if not args.check:
                return serve(args.port, host=args.host)
            obj = self_check()
        elif args.command == "rlvr-check":
            obj = _rollout(args)
        elif args.command == "demo":
            from .demo import demo, render

            obj = demo()
            if not args.json:
                sys.stdout.write(render(obj))
                return 0
        elif args.command == "eval":
            from .eval.paired_review import evaluate

            obj = evaluate(args)
        elif args.command == "scope":
            from .gate import inspect_gate
            from .parser import excluded_path, parse_repo

            def document(path):
                if path is None:
                    return None
                if not path.is_absolute() and (Path(args.repo) / path).is_file():
                    candidate = Path(args.repo) / path
                    if not candidate.resolve().is_relative_to(Path(args.repo).resolve()):
                        raise ValueError("escaped companion")
                    path = candidate
                if excluded_path(path):
                    raise ValueError("excluded document")
                return path.read_text(encoding="utf-8")

            if args.coverage and not args.tex:
                raise ValueError("coverage requires the corresponding claim")
            obj = inspect_gate(
                parse_repo(args.repo),
                args.root,
                tex=document(args.tex),
                coverage=document(args.coverage),
            )
        elif args.command == "manifest":
            from .manifest_patch import patch_file

            report = scan(args.repo, mapping=args.mapping)
            sys.stdout.buffer.write(patch_file(args.manifest, args.schema, report["ledger"]))
            return 0
        elif args.command == "replay":
            from dataclasses import asdict

            from .replay_worker import check_payload

            result = check_payload(args.target, args.bundle)
            print(json.dumps(asdict(result)))
            return {"verified": 0, "rejected": 1, "not_checked": 2}[result.status]
        elif args.command == "preflight":
            from .parser import excluded_path
            from .receipts import ingest_receipt

            if excluded_path(args.receipt):
                raise ValueError("excluded receipt")
            report = scan(args.repo, roots=args.roots, export=args.export)
            result = ingest_receipt(
                loads(args.receipt.read_bytes()),
                snapshot_id=report["ledger"]["snapshot_id"],
                targets=list(report["headlines"]),
                commit=args.commit,
                export=report.get("export"),
            )
            print(json.dumps(result))
            return {"observed_pass": 0, "rejected": 1, "not_checked": 2}[result["status"]]
        elif args.command == "diff":
            from .diff import diff, render

            obj = diff(**{k: v for k, v in vars(args).items() if k not in {"command", "json"}})
            if not args.json:
                sys.stdout.write(render(obj))
                return 0
        elif args.command == "trace":
            from .export_ir import load_export
            from .parser import parse_repo

            ir = load_export(args.export, backend=args.backend)
            obj = ir.trace(
                args.root,
                symbols=parse_repo(args.repo).decls if args.repo else None,
                budget=args.budget,
            )
            if args.explain_edges:
                obj.update(ir.fingerprints(args.root))
                if ir.native_stats:
                    from .native import projection_sites

                    obj.update(
                        native=ir.native_stats, lexical_sites=list(projection_sites(ir, args.root))
                    )
        elif args.command == "uniform":
            from .shared_witness import Problem, solve, verify

            table = Problem(**loads(args.problem.read_bytes()))
            if args.verify:
                return 0 if verify(table, loads(args.verify.read_bytes())) else 1
            obj = solve(table)
        elif args.command == "policy":
            from .ledger import SCHEMA, classify

            ledger = loads(args.ledger.read_bytes())
            rows = ledger["rows"]
            if ledger["schema"] != SCHEMA or digest(rows) != ledger["row_digest"] or not rows:
                raise ValueError("invalid or empty ledger")
            if any(classify(r["policy_inputs"]) != r["outcome"] for r in rows):
                raise ValueError("policy mismatch")
            blocked = any(r["outcome"] in ("TRUST_BLOCK", "P0_FORMAL", "P0_REPORT") for r in rows)
            return int(
                blocked or args.require_reviewed and any(r["outcome"] == "REVIEW" for r in rows)
            )
        elif args.backend != "lean" and (output := _software_report(args)) is not None:
            if isinstance(output, str):
                print(output)
                return 0
            obj = output
        else:
            report = scan(
                args.repo,
                tex=args.tex,
                export=args.export,
                export_timeout=args.export_timeout if args.export_timeout is not None else 120,
                export_cache=args.export_cache,
                lean4export_bin=args.lean4export_bin,
                strict_export=args.strict_export,
                cone_out=args.cone_out,
                full_cone=args.full_cone,
                roots=args.roots,
                mapping=args.mapping,
                findings_only=args.format == "sarif",
            )
            if args.export == "auto" and args.format not in ("json", "ledger", "sarif"):
                print(json.dumps(report["auto_export"], ensure_ascii=True), file=sys.stderr)
            if args.format == "sarif":
                print(json.dumps(sarif(report), ensure_ascii=False, allow_nan=False))
                return 0
            from . import adapters

            ledger = report["ledger"]
            if args.format == "md":
                sys.stdout.write(markdown(report))
                return 0
            if args.format == "html":
                from .html_report import dashboard

                sys.stdout.write(dashboard(ledger))
                return 0
            if args.format == "formalization.yaml":
                sys.stdout.write(adapters.formalization_yaml(ledger))
                return 0
            obj = {
                "json": lambda: report,
                "ledger": lambda: ledger,
                "palomar": lambda: adapters.palomar(ledger),
            }[args.format]()
        print(json.dumps(obj, indent=2, ensure_ascii=False, sort_keys=True, allow_nan=False))
    except (OSError, EOFError, ValueError, TypeError, KeyError, tarfile.TarError) as exc:
        parser.error(str(exc))
    return 0
