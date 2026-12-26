"""Check the two release archives and the long description before upload."""

import base64
import configparser
import csv
import hashlib
import re
import tarfile
import zipfile
from email.parser import BytesParser
from pathlib import Path, PurePosixPath

ROOT = Path(__file__).resolve().parents[1]
DIST = ROOT / "dist"
WHEEL = "speccone-1.2.0-py3-none-any.whl"
SDIST = "speccone-1.2.0.tar.gz"
INFO = "speccone-1.2.0.dist-info/"
RAW = "https://raw.githubusercontent.com/formalaudit/speccone/main/docs/assets/"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def safe(name):
    path = PurePosixPath(name)
    banned = {
        ".git",
        ".venv",
        ".work",
        "build",
        "dist",
        "..",
        "__pycache__",
        ".pytest_cache",
        ".ruff_cache",
        ".DS_Store",
    }
    require(not path.is_absolute() and not banned.intersection(path.parts), name)
    require(path.suffix not in {".pyc", ".pyo", ".so", ".exe", ".dylib"}, name)


def metadata(raw):
    headers = BytesParser().parsebytes(raw)
    require(headers["Name"] == "speccone" and headers["Version"] == "1.2.0", "identity")
    require(headers["Description-Content-Type"] == "text/markdown", "description type")
    require(headers["License-Expression"] == "MIT", "license")
    description = raw.decode().split("\n\n", 1)[1].rstrip()
    require(description == (ROOT / "PYPI.md").read_text(encoding="utf-8").rstrip(), "description")
    images = re.findall(r"!\[[^\]]*\]\(([^)]+)\)", description)
    require(images, "missing image")
    for url in images:
        name = url.removeprefix(RAW)
        require(url.startswith(RAW) and re.fullmatch(r"[a-z0-9_]+\.svg", name), url)
        require((ROOT / "docs/assets" / name).is_file(), name)
    urls = {item.split(", ", 1)[0] for item in headers.get_all("Project-URL", [])}
    require(urls == {"Homepage", "Repository", "Issues", "Documentation"}, "project links")


def main():
    require({p.name for p in DIST.iterdir()} == {WHEEL, SDIST}, "unexpected release files")
    with zipfile.ZipFile(DIST / WHEEL) as wheel:
        require(wheel.testzip() is None, "corrupt wheel")
        names = wheel.namelist()
        require(len(names) == len(set(names)), "duplicate wheel member")
        for name in names:
            safe(name)
            require(name.startswith(("speccone/", INFO)), name)
        entries = list(csv.reader(wheel.read(INFO + "RECORD").decode().splitlines()))
        require(sorted(row[0] for row in entries) == sorted(names), "RECORD inventory")
        for name, digest, size in entries:
            if name == INFO + "RECORD":
                require(not digest and not size, "RECORD self-reference")
                continue
            data = wheel.read(name)
            sha = base64.urlsafe_b64encode(hashlib.sha256(data).digest()).decode().rstrip("=")
            require(digest == "sha256=" + sha and size == str(len(data)), name)
        metadata(wheel.read(INFO + "METADATA"))
        package = {n: wheel.read(n) for n in names if n.startswith("speccone/")}
    source = {}
    with tarfile.open(DIST / SDIST) as archive:
        for entry in archive:
            safe(entry.name)
            require(entry.name.split("/", 1)[0] == "speccone-1.2.0", entry.name)
            if entry.isdir():
                continue
            name = entry.name.split("/", 1)[1]
            require(entry.isfile() and name not in source, name)
            source[name] = archive.extractfile(entry).read()
    metadata(source["PKG-INFO"])
    require(source["PYPI.md"] == (ROOT / "PYPI.md").read_bytes(), "sdist description")
    require(package == {k: v for k, v in source.items() if k.startswith("speccone/")}, "parity")
    for name, data in source.items():
        if name == "PKG-INFO" or name.startswith("speccone.egg-info/"):
            continue
        original = (ROOT / name).read_bytes()
        if name == "setup.cfg":
            # setuptools serializes the two default egg_info flags into the sdist.
            cfg = configparser.ConfigParser()
            cfg.read_string(data.decode())
            require(dict(cfg["egg_info"]) == {"tag_build": "", "tag_date": "0"}, name)
            require(data.split(b"[egg_info]")[0].rstrip() == original.rstrip(), name)
        else:
            require(data == original, name)
    print(f"Verified {len(names)} wheel entries and {len(source)} sdist files.")


if __name__ == "__main__":
    main()
