"""Real subprocess transport with a recorded Lean 4.36.0 proof and hermetic tools."""

import json
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

from speccone.canonical import file_hash
from speccone.checks import scan
from speccone.cli import main
from speccone.diff import diff
from speccone.sarif import sarif
from speccone.web import engine_bridge

FIX = Path(__file__).parent / "fixtures/typeclasses"
STREAM = FIX / "forwarded.ndjson"


def script(path, body):
    path.write_text(f"#!{sys.executable} -S\n" + body)
    path.chmod(0o700)


@pytest.fixture
def tools(tmp_path, monkeypatch):
    repo = tmp_path / "repo with spaces; echo unsafe"
    repo.mkdir()
    shutil.copy(FIX / "adversarial/Smuggled.lean", repo)
    (repo / "lakefile.toml").write_text('name = "sample"\n')
    (repo / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n")
    bin_dir = tmp_path / "bin"
    bin_dir.mkdir()
    script(
        bin_dir / "lake",
        """import os, sys
assert sys.argv[1] == 'env'
assert os.path.isabs(sys.argv[2])
os.environ['TEST_LAKE_ENV'] = '1'
os.execv(sys.argv[2], sys.argv[2:])
""",
    )
    script(
        bin_dir / "lean4export",
        """import json, os, sys, time
from pathlib import Path
if sys.argv[1:] == ['--version']:
    print(os.environ.get('TEST_VERSION', '3.1.0'))
    sys.exit(0)
assert os.environ['TEST_LAKE_ENV'] == '1'
with open('calls', 'a') as f:
    print(json.dumps(sys.argv[1:]), file=f)
mode = os.environ.get('TEST_MODE')
if mode == 'timeout':
    time.sleep(20)
if mode == 'fail':
    sys.stderr.write('diagnostic' * 100000)
    sys.exit(3)
if mode == 'garbage':
    print('not an export')
    sys.exit(0)
if mode == 'mutate':
    Path('new.lean').write_text('-- changed during export')
sys.stdout.buffer.write(Path(os.environ['TEST_STREAM']).read_bytes())
""",
    )
    monkeypatch.setenv("PATH", str(bin_dir))
    monkeypatch.setenv("TEST_STREAM", str(STREAM))
    monkeypatch.setenv("SPECCONE_IR_BACKEND", "python")
    return repo, bin_dir, tmp_path / "cache"


def automatic(tools, **opts):
    repo, _, cache = tools
    return scan(repo, roots=["forwarded"], export="auto", export_cache=cache, **opts)


def test_default_scan_never_launches_tools(tools, monkeypatch, capsys):
    repo, _, cache = tools
    (repo / "lakefile.lean").write_text("#eval IO.println 42")
    (repo / "speccone.json").write_text("[]")

    def deny(*a, **kw):
        pytest.fail("static execution crossed the subprocess boundary")

    monkeypatch.setattr(subprocess, "Popen", deny)
    monkeypatch.setattr(shutil, "which", deny)
    for backend in ("auto", "lean"):
        assert main(["scan", str(repo), "--backend", backend]) == 0
        obj = json.loads(capsys.readouterr().out)
        assert obj["mode"] == "source" and "auto_export" not in obj
    assert engine_bridge._read(repo)["mode"] == "source"
    assert diff(repo, repo)["changes"]
    with pytest.raises(OSError):
        diff(repo, repo, old_export="auto")
    with pytest.raises(SystemExit):
        main(["scan", str(repo), "--exp", "auto"])
    assert not cache.exists() and not (repo / "calls").exists()


def test_export_one_command_and_cache(tools, capsys, monkeypatch):
    repo, bin_dir, cache = tools
    exporter = bin_dir / "custom exporter;false"
    (bin_dir / "lean4export").rename(exporter)
    args = [
        "scan",
        str(repo),
        "--root",
        "forwarded",
        "--export",
        "auto",
        "--lean4export-bin",
        str(exporter),
        "--export-cache",
        str(cache),
        "--strict-export",
    ]
    assert main(args) == 0
    report = json.loads(capsys.readouterr().out)
    assert report["auto_export_status"] == "ok"
    assert report["evidence_tier"] == "kernel_export"
    assert report["auto_export"]["backend"] == "python"
    assert report["evidence"]["export"] and not report["evidence"]["replay"]
    assert report["ledger"]["pins"]["export_hash_or_null"] == file_hash(STREAM)
    assert report["ledger"]["rows"][0]["artifact_trust"] == "NOT_CHECKED"
    kernel = report["headlines"]["forwarded"]["kernel"]
    assert kernel["status"] == "present" and "SmuggledClass.upper" in kernel["value_refs"]
    assert report["export"]["meta"]["lean"]["version"] == "4.36.0"
    assert json.loads((repo / "calls").read_text()) == ["Smuggled", "--", "forwarded"]
    monkeypatch.delenv("SPECCONE_IR_BACKEND")
    assert main(args) == 0
    cached = json.loads(capsys.readouterr().out)
    assert cached["auto_export_status"] == "cache_hit"
    assert cached["ledger"]["row_digest"] == report["ledger"]["row_digest"]
    assert cached["headlines"] == report["headlines"]
    assert len((repo / "calls").read_text().splitlines()) == 1


@pytest.mark.parametrize(
    "pin",
    [
        "lean-toolchain",
        "lakefile.toml",
        "lakefile.lean",
        "lake-manifest.json",
        "Helper.lean",
        "version",
        "binary",
    ],
)
def test_content_pins(tools, pin, monkeypatch):
    repo, bin_dir, _ = tools
    before = automatic(tools)
    if pin == "version":
        monkeypatch.setenv("TEST_VERSION", "3.1.1")
    elif pin == "binary":
        with (bin_dir / "lean4export").open("a") as f:
            f.write("\n# rebuilt\n")
    else:
        with (repo / pin).open("a") as f:
            f.write("\n")
    after = automatic(tools)
    assert after["auto_export_status"] == "ok"
    assert before["auto_export"]["cache_key"] != after["auto_export"]["cache_key"]
    assert len((repo / "calls").read_text().splitlines()) == 2


@pytest.mark.parametrize(
    "mode,status",
    [
        ("lake", "missing_tool"),
        ("lean4export", "missing_tool"),
        ("no_lakefile", "no_lakefile"),
        ("fail", "failed"),
        ("garbage", "failed"),
        ("mutate", "failed"),
        ("timeout", "timeout"),
    ],
)
def test_degradation(tools, mode, status, monkeypatch):
    repo, bin_dir, cache = tools
    if mode in ("lake", "lean4export"):
        (bin_dir / mode).unlink()
    elif mode == "no_lakefile":
        (repo / "lakefile.toml").unlink()
    else:
        monkeypatch.setenv("TEST_MODE", mode)
    report = automatic(tools, export_timeout=2 if mode == "timeout" else 5)
    assert report["mode"] == "source" and report["evidence_tier"] == "source_fallback"
    assert report["auto_export_status"] == status and not report["evidence"]["export"]
    assert "export" not in report and "kernel" not in report["headlines"]["forwarded"]
    assert report["ledger"]["pins"]["export_hash_or_null"] is None
    assert report["ledger"]["auto_export"] == report["auto_export"]
    assert sarif(report)["runs"][0]["properties"]["auto_export"] == report["auto_export"]
    assert not list(cache.glob("*"))
    assert len(report["auto_export"]["message"]) <= 4096
    if mode == "fail":
        assert "diagnostic" in report["diagnostics"][0]
    if mode == "timeout":
        assert (repo / "calls").is_file()


def test_strict_and_invalid_options(tools, capsys):
    repo, bin_dir, cache = tools
    (bin_dir / "lake").unlink()
    args = ["scan", str(repo), "--root", "forwarded"]
    with pytest.raises(SystemExit) as error:
        main(args + ["--export", "auto", "--strict-export"])
    result = capsys.readouterr()
    assert error.value.code == 2 and not result.out and "missing_tool" in result.err
    assert "Traceback" not in result.err
    for extra in (
        ["--strict-export"],
        ["--export-cache", str(cache)],
        ["--export", "auto", "--export-timeout", "nan"],
        ["--export", "auto", "--export-timeout", "0"],
    ):
        with pytest.raises(SystemExit):
            main(args + extra)


def test_no_partial_or_wrong_root_cache(tools):
    repo, _, cache = tools
    out = scan(repo, export="auto", export_cache=cache, roots=["named"])
    assert out["auto_export_status"] == "failed" and "named" in out["auto_export"]["message"]
    assert not list(cache.glob("*"))
    automatic(tools)
    (stream,) = cache.glob("*.ndjson")
    stream.write_bytes(b"corrupted")
    assert automatic(tools)["auto_export_status"] == "ok"
    assert stream.read_bytes() == STREAM.read_bytes()
    stream.unlink()
    stream.symlink_to(repo / "Smuggled.lean")
    assert automatic(tools)["auto_export_status"] == "failed"
    assert (
        stream.is_symlink()
        and stream.read_bytes() == (FIX / "adversarial/Smuggled.lean").read_bytes()
    )


def test_nested_module_and_option_like_input(tools):
    repo, _, cache = tools
    (repo / "src/Lib").mkdir(parents=True)
    target = repo / "src/Lib/Here.lean"
    (repo / "Smuggled.lean").rename(target)
    (repo / "lakefile.toml").write_text('name = "study"\nsrcDir = "src"')
    assert automatic(tools)["auto_export"]["modules"] == ["Lib.Here"]
    target.rename(repo / "--injection.lean")
    assert automatic(tools)["auto_export_status"] == "failed"
    assert len((repo / "calls").read_text().splitlines()) == 1
    assert len(list(cache.glob("*.ndjson"))) == 1


def test_timeout_in_version_probe_leaves_no_cache(tools):
    repo, bin_dir, cache = tools
    script(bin_dir / "lean4export", "import time\ntime.sleep(20)\n")
    report = automatic(tools, export_timeout=0.2)
    assert report["auto_export_status"] == "timeout"
    assert not (repo / "calls").exists() and not list(cache.glob("*"))


def test_bad_module_or_cache_cannot_start_lake(tools, monkeypatch, tmp_path):
    repo, _, cache = tools
    cache.symlink_to(tmp_path, target_is_directory=True)

    def deny(*a, **kw):
        pytest.fail("unsafe export reached a subprocess")

    monkeypatch.setattr(subprocess, "Popen", deny)
    assert automatic(tools)["auto_export_status"] == "failed"
    with pytest.raises(ValueError, match="unknown theorem"):
        scan(repo, export="auto", roots=["--not-a-root"])
    (repo / "Smuggled.lean").rename(repo / "-bad.lean")
    assert scan(repo, export="auto")["auto_export_status"] == "failed"


def test_missing_tool_cli_ledger_and_sarif(tools, capsys):
    repo, bin_dir, _ = tools
    (bin_dir / "lean4export").unlink()
    args = ["scan", str(repo), "--export", "auto", "--root", "forwarded"]
    for fmt in ("json", "ledger", "sarif"):
        assert main(args + ["--format", fmt]) == 0
        output = json.loads(capsys.readouterr().out)
        data = output["runs"][0]["properties"] if fmt == "sarif" else output
        assert data["auto_export"]["auto_export_status"] == "missing_tool"
        assert data["auto_export"]["evidence_tier"] == "source_fallback"
