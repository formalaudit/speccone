"""Opt-in source snapshots. Supply one directory per short name."""

from __future__ import annotations

import os
from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class Case:
    key: str

    def repo(self, base):
        return base / self.key


CASES = [
    Case("smooth"),
    Case("brown"),
    Case("minkowski"),
    Case("outer"),
    Case("diffusion"),
    Case("negative"),
    Case("sharp"),
    Case("compact"),
    Case("magnetic"),
    Case("highdim"),
    Case("smoothmag"),
    Case("unique"),
    Case("wahl"),
    Case("hermite"),
    Case("ajt"),
    Case("ivrii"),
    Case("minkowski-v5"),
    Case("outer-v3"),
]
INDEX = {c.key: c for c in CASES}


def corpus_root():
    if folder := os.environ.get("LEAN_BUNDLE_ROOT"):
        return Path(folder)
    return None
