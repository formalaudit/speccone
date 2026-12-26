"""Refresh the standalone Space from the installed package's source tree."""

from pathlib import Path
from shutil import copyfile

ROOT = Path(__file__).resolve().parents[1]
PACKAGE = ROOT / "speccone"
SPACE = ROOT / "hf_space"
MODULES = (
    "__init__ canonical checks cone contracts demo diff export_ir flow latex_align "
    "instance_index ledger obligation_match parser proof_closure receipts reverse_index sarif skeleton "
    "eval/__init__ eval/junk native/__init__ neurosymbolic/__init__ neurosymbolic/protocol"
).split()


def sources():
    yield ROOT / "LICENSE", SPACE / "LICENSE"
    for path in sorted((PACKAGE / "web").iterdir()):
        if path.suffix in {".py", ".css", ".js"}:
            yield path, SPACE / path.name
    files = [f"{name}.py" for name in MODULES] + ["policy.json", "native/ir_walk.cpp"]
    files.extend(
        p.relative_to(PACKAGE)
        for p in sorted((PACKAGE / "snapshots").glob("*/*"))
        if p.suffix in {".lean", ".md", ".json"}
    )
    for name in files:
        yield PACKAGE / name, SPACE / "_speccone" / name


if __name__ == "__main__":
    for source, dest in sources():
        dest.parent.mkdir(parents=True, exist_ok=True)
        copyfile(source, dest)
