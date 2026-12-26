"""Offline developer examples must work from an unpacked source distribution."""

import json
import subprocess
import sys
from pathlib import Path

import pytest
import yaml

from examples import render_ci
from examples.rlvr_shadow import Shadow
from speccone.rlvr_gate import FrozenContract

ROOT = Path(__file__).resolve().parents[1]


def test_shadow_demo_preserves_scores():
    summary = json.loads(
        subprocess.check_output([sys.executable, "-m", "examples.rlvr_shadow"], cwd=ROOT)
    )
    assert summary["scored"] == 2 and summary["would_change"] == 1
    assert summary["would_block"] == 1 and summary["rules"] == {"R1": 1}
    assert summary["mean_reward_delta"] == -0.4


def test_shadow_counts_unscored_inputs_separately():
    shadow = Shadow(FrozenContract("t", "True"))
    assert shadow.observe("skipped", None) is None
    assert shadow.observe("x" * 65537, 1.0) == 1.0
    assert shadow.observe(None, 0.3) == 0.3
    data = shadow.dashboard()
    assert data["skipped"] == data["too_large"] == data["invalid"] == 1
    assert data["received"] == 3 and data["scored"] == 0
    assert data["would_block_rate"] is data["mean_reward_delta"] is data["p95_bucket"] is None


def test_ci_preview_works_without_git(tmp_path):
    preview = subprocess.check_output(
        [sys.executable, str(ROOT / "examples/render_ci.py")], cwd=tmp_path, text=True
    )
    assert "Local preview" in preview and "3 pinned steps" in preview
    assert "security-events" not in preview and "upload-sarif" not in preview
    assert not list(tmp_path.iterdir())


def test_ci_pinned_caller_is_read_only():
    pin = "0123456789abcdef" * 2 + "12345678"
    parsed = yaml.safe_load(render_ci.caller(pin))
    assert parsed["on"] == ["pull_request"]
    assert parsed["permissions"] == {"contents": "read"}
    assert parsed["jobs"]["audit"]["uses"].endswith("/" + render_ci.WORKFLOW + "@" + pin)
    with pytest.raises(ValueError):
        render_ci.caller("main")
    with pytest.raises(ValueError):
        render_ci.pinned_actions("  - uses: actions/checkout@main")
