"""Refresh the standalone Space from the installed package's source tree."""

from pathlib import Path
from shutil import copyfile

ROOT = Path(__file__).resolve().parents[1]
PACKAGE = ROOT / "speccone"
SPACE = ROOT / "hf_space"


def sources():
    yield ROOT / "LICENSE", SPACE / "LICENSE"
    for source in sorted(PACKAGE.rglob("*")):
        relative = source.relative_to(PACKAGE)
        if "__pycache__" in relative.parts or source.is_symlink() or not source.is_file():
            continue
        if source.suffix not in {".py", ".cpp", ".css", ".js", ".json", ".lean", ".md"}:
            continue
        yield source, SPACE / "_speccone" / relative
        if relative.parent == Path("web"):
            yield source, SPACE / source.name


if __name__ == "__main__":
    for source, dest in sources():
        dest.parent.mkdir(parents=True, exist_ok=True)
        copyfile(source, dest)
