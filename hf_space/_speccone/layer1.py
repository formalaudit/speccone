"""Bridge the pinned MIT Layer 1 implementation to the CLI, dashboard and held-out evaluation."""

from __future__ import annotations

from speccone.neurosymbolic.witness_engine import Dossier, Invalid

from .checks import Analyzer
from .cone import dossier as raw_dossier
from .parser import Project, read_sources

__all__ = ["Static", "Project", "tag", "read_sources"]

TAGS = {
    "S0": "T7",
    "S1": "T1",
    "S2": "T2",
    "S3": "T6",
    "S4": "T4",
    "S5": "T3",
    "S6": "T4",
    "unresolved_mapping": None,
}


def tag(finding):
    if finding["rule"] == "S4" and finding["evidence"].get("domain") in (
        "algorithm",
        "complexity",
        "oracle",
        "oracle complexity",
    ):
        return "T5"
    return TAGS[finding["rule"]]


class Static:
    def __init__(self, sources, names=None, tex=None, ir=None):
        self.project = Project(sources)
        if names is not None:
            names = sorted(set(names))
            for n in names:
                if n not in self.project.decls or not self.project.decls[n].theorem:
                    raise Invalid("missing theorem: " + n)
            self.project.headlines = names
        if not self.project.headlines:
            raise Invalid("no theorem roots found")
        self.analyzer = Analyzer(self.project, ir)
        self.report = self.analyzer.run(tex)
        self.flags = {n: [] for n in self.project.headlines}
        for f in self.report["findings"]:
            for n in f["roots"]:
                self.flags[n].append(f)
            if not f["roots"] and f["rule"] == "S0":
                for n, (_, deps) in self.analyzer.cones.items():
                    if f["declaration"] in deps:
                        self.flags[n].append(f)

    def dossier(self, name, latex, coverage=""):
        raw = raw_dossier(self.analyzer, self.report, name)
        return Dossier.from_layer1(raw, latex, coverage)

    def cone(self, name):
        return self.dossier(name, "(unpaired)").cone

    def signals(self, name):
        return [f for f in self.flags[name] if f["severity"] in ("error", "warning")]
