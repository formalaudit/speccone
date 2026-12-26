"""Read only bounded regular files. Never give a mutable project tree to a static scanner."""

from __future__ import annotations

import os
import stat
from contextlib import contextmanager
from pathlib import Path
from tempfile import TemporaryDirectory

from .canonical import loads
from .parser import eligible, excluded_path

_MANIFESTS = {"lean-toolchain", "lakefile.lean", "lakefile.toml", "lake-manifest.json"}
_EXTENSIONS = {
    "lean": {".lean"},
    "dafny": {".dfy"},
    "verus": {".rs"},
    "software": {".lean", ".dfy", ".rs"},
    "auto": {".lean", ".dfy", ".rs"},
}
_NOFOLLOW = (
    os.open in os.supports_dir_fd and os.scandir in os.supports_fd and hasattr(os, "O_NOFOLLOW")
)


def _path(value):
    if not isinstance(value, str) or not value.strip() or "\\" in value or "\0" in value:
        raise ValueError("invalid path")
    path = Path(value)
    if ".." in path.parts or any(ord(c) < 32 for c in value):
        raise ValueError("path traversal is not allowed")
    return path


@contextmanager
def _open(path, parent=None):
    """Pin each directory before looking up its children, including mapped documents."""
    if not _NOFOLLOW:
        # Only for unjailed operation on platforms without openat.
        if path.is_symlink() or not (path.is_dir() or path.is_file()):
            raise ValueError("expected a regular file or directory")
        yield path
        return
    flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK
    fd = os.open("." if parent is not None else path.anchor, flags | os.O_DIRECTORY, dir_fd=parent)
    try:
        parts = path.parts if parent is not None else path.parts[1:]
        for index, component in enumerate(parts):
            mode = os.stat(component, dir_fd=fd, follow_symlinks=False).st_mode
            if not (stat.S_ISDIR(mode) or stat.S_ISREG(mode)):
                raise ValueError("symlink or special file refused")
            child = os.open(
                component, flags | (os.O_DIRECTORY if index + 1 < len(parts) else 0), dir_fd=fd
            )
            os.close(fd)
            fd = child
        yield fd
    finally:
        os.close(fd)


class Workspace:
    def __init__(self, root=None):
        self.base = None
        if root is not None:
            if not _NOFOLLOW:
                raise ValueError(
                    "workspace confinement requires descriptor-relative no-follow opens"
                )
            self.base = Path(root).absolute()
            self.root = self.base.resolve(strict=True)
            if not self.root.is_dir() or excluded_path(self.root):
                raise ValueError("workspace root must be an allowed directory")

    def resolve(self, value):
        path = _path(value)
        if self.base is None:
            # Resolve OS aliases such as /tmp on macOS, retaining the final component.
            path = path.absolute()
            path = path.parent.resolve(strict=True) / path.name
        else:
            if path.is_absolute():
                if path.is_relative_to(self.base):
                    path = path.relative_to(self.base)
                elif path.is_relative_to(self.root):
                    path = path.relative_to(self.root)
                else:
                    raise ValueError("path outside --workspace-root")
            path = self.root / path
        if excluded_path(path):
            raise ValueError("excluded or symlinked path")
        return path

    @contextmanager
    def project(self, value, *, backend="lean", mapping=None, companions=False):
        source = self.resolve(value)
        with TemporaryDirectory(prefix="sc-mcp-") as temp, _open(source) as handle:
            dest = Path(temp) / "project"
            dest.mkdir()
            copy = _Snapshot(dest, _EXTENSIONS[backend], jailed=self.base is not None)
            directory = stat.S_ISDIR(os.fstat(handle).st_mode) if _NOFOLLOW else source.is_dir()
            if not directory:
                if source.suffix not in copy.extensions or mapping is not None:
                    raise ValueError("expected a project directory or supported source file")
                copy.save(handle, Path(source.name))
                yield dest / source.name
                return
            copy.sources(handle, Path())
            if companions:
                copy.optional(source / "paper/main.tex", Path("paper/main.tex"))
            if mapping is not None or companions:
                filename = _path(mapping) if mapping is not None else Path("speccone.json")
                if filename.suffix != ".json":
                    raise ValueError("expected a JSON mapping file")
                try:
                    with _open(self.resolve(str(source / filename))) as handle:
                        raw = copy.save(handle, Path("speccone.json"), limit=256 << 10)
                except FileNotFoundError:
                    raw = None
                    if mapping is not None:
                        if filename.is_absolute():
                            raise
                        with _open(self.resolve(mapping)) as handle:
                            raw = copy.save(handle, Path("speccone.json"), limit=256 << 10)
                if raw is not None:
                    copy.documents(source, loads(raw))
            yield dest


class _Snapshot:
    """Only selected extensions, manifest pins, and explicitly quoted documents are copied."""

    def __init__(self, dest, extensions, *, jailed):
        self.dest, self.extensions, self.jailed = dest, extensions, jailed
        self.entries = self.count = self.size = 0

    def save(self, handle, name, *, limit=8 << 20):
        if _NOFOLLOW:
            info = os.fstat(handle)
            if self.jailed and info.st_nlink != 1:
                raise ValueError("hard-linked file in workspace")
            if not stat.S_ISREG(info.st_mode) or info.st_size > limit:
                raise ValueError("expected a bounded regular file")
            stream = os.fdopen(handle, "rb", closefd=False)
        else:
            stream = handle.open("rb")
        with stream:
            data = stream.read(limit + 1)
        self.count += 1
        self.size += len(data)
        if len(data) > limit or self.count > 4096 or self.size > 32 << 20:
            raise ValueError("project exceeds MCP source budget")
        target = self.dest / name
        target.parent.mkdir(parents=True, exist_ok=True)
        with target.open("xb") as output:
            output.write(data)
        return data

    def sources(self, folder, relative):
        if len(relative.parts) > 64:
            raise ValueError("project exceeds MCP depth limit")
        with os.scandir(folder) as entries:
            for entry in entries:
                self.entries += 1
                if self.entries > 100_000:
                    raise ValueError("project exceeds MCP directory budget")
                if not eligible(entry.name) or entry.name == "__pycache__":
                    continue
                name = relative / entry.name
                if entry.is_symlink():
                    raise ValueError("symlink in project")
                directory = entry.is_dir(follow_symlinks=False)
                if (
                    not directory
                    and name.suffix not in self.extensions
                    and str(name) not in _MANIFESTS
                ):
                    continue
                path = Path(entry.name) if _NOFOLLOW else Path(entry.path)
                with _open(path, folder) as handle:
                    if directory:
                        self.sources(handle, name)
                    else:
                        self.save(handle, name)

    def optional(self, path, relative):
        try:
            with _open(path) as handle:
                self.save(handle, relative, limit=1 << 20)
        except FileNotFoundError:
            pass

    def documents(self, source, items):
        if not isinstance(items, list) or len(items) > 256:
            raise ValueError("expected at most 256 scope mappings")
        count = 0
        for item in items:
            if not isinstance(item, dict) or not isinstance(item.get("roots"), list):
                raise ValueError("invalid scope mapping")
            count += max(1, len(item["roots"]))
            name = _path(item.get("file"))
            if (
                count > 512
                or name.is_absolute()
                or not eligible(str(name))
                or name.suffix not in {".tex", ".txt", ".md"}
            ):
                raise ValueError("invalid mapped document or too many roots")
            if not (self.dest / name).exists():
                with _open(source / name) as handle:
                    self.save(handle, name, limit=1 << 20)
