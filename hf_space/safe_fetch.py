"""Public GitHub archives only. Never extract an archive into an existing tree."""

from __future__ import annotations

import gzip
import http.client
import io
import ipaddress
import os
import re
import socket
import ssl
import stat
import struct
import tarfile
import tempfile
import time
import unicodedata
import zipfile
import zlib
from collections import OrderedDict
from contextlib import contextmanager
from pathlib import Path

MAX_ARCHIVE_BYTES = 25_000_000
MAX_EXPANDED_BYTES = 25_000_000
MAX_FILES = 1_500
MAX_LEAN_LINES = 250_000
TIMEOUT = 11.5
HOST = "codeload.github.com"
CACHE_TTL = 90
CACHE_BYTES = 32_000_000
CACHE_SIZE = 6
_CACHE = OrderedDict()
_COOLDOWN = 0.0
_REPO = re.compile(
    r"https://github\.com/([A-Za-z0-9](?:[A-Za-z0-9-]{0,37}[A-Za-z0-9])?)/([A-Za-z0-9_.-]{1,100})"
)
_REF = re.compile(r"[a-zA-Z0-9_][a-zA-Z0-9_.-]*(?:/[a-zA-Z0-9_][a-zA-Z0-9_.-]*)*")
_BAD_ARCHIVE = "Invalid or unsupported archive. Choose a regular .tar.gz or .zip project."
_LIMIT = "Archive exceeds 25 MB compressed or expanded. Choose a smaller project."
_RATE = "GitHub is rate limiting archive access. Try again later or upload a local archive."


class WebError(ValueError):
    """Only these fixed messages are safe to show in a response."""

    def __init__(self, message, status=400):
        super().__init__(message)
        self.status = status


def remaining(end):
    left = end - time.monotonic()
    if left <= 0:
        raise WebError("Audit timed out. Try a smaller project or a local archive.", 504)
    return left


def validate_github_url(url, ref=""):
    match = _REPO.fullmatch(url) if isinstance(url, str) else None
    if not match or match[2] in {".", ".."} or match[2].lower().endswith(".git"):
        raise WebError("Use exactly https://github.com/owner/repo with no suffix or query.")
    if ref is None or ref == "":
        ref = "HEAD"
    if (
        not isinstance(ref, str)
        or len(ref) > 128
        or not _REF.fullmatch(ref)
        or ".." in ref
        or any(p.endswith((".", ".lock")) for p in ref.split("/"))
    ):
        raise WebError("Use a branch name or commit SHA in the separate revision field.")
    return match[1], match[2], ref


def _resolve():
    # Check the complete DNS answer, then dial a numeric IP, never a second name lookup.
    answers = socket.getaddrinfo(HOST, 443, type=socket.SOCK_STREAM)
    targets = []
    for family, _, _, _, addr in answers:
        ip = ipaddress.ip_address(addr[0])
        if (
            family not in {socket.AF_INET, socket.AF_INET6}
            or not ip.is_global
            or ip.is_multicast
            or ip.is_reserved
            or ip.is_loopback
            or ip.is_link_local
            or (
                ip.version == 6
                and (
                    ip.ipv4_mapped
                    or ip.sixtofour
                    or ip.teredo
                    or ip not in ipaddress.ip_network("2000::/3")
                )
            )
        ):
            raise WebError("GitHub did not resolve to a safe public address.", 502)
        targets.append((family, (str(ip), 443)))
    if not targets:
        raise WebError("GitHub is unavailable. Try a local archive.", 502)
    return targets[0]


def _read_response(response, sock, end):
    global _COOLDOWN
    if response.status in (403, 429):
        _COOLDOWN = time.monotonic() + 60
        raise WebError(_RATE, 429)
    if 300 <= response.status < 400:
        raise WebError("GitHub redirect rejected. Use the current repository URL.", 502)
    if response.status == 404:
        raise WebError("Public repository or revision not found. Check the URL and ref.", 404)
    if response.status != 200 or response.getheader("Content-Encoding", "identity") != "identity":
        raise WebError("GitHub did not return an archive. Try a local archive.", 502)
    length = response.getheader("Content-Length")
    if length is not None:
        if not re.fullmatch(r"[0-9]{1,16}", length) or response.getheader("Transfer-Encoding"):
            raise WebError("Invalid GitHub response length.", 502)
        if int(length) > MAX_ARCHIVE_BYTES:
            raise WebError(_LIMIT, 413)
    body = bytearray()
    while True:
        sock.settimeout(remaining(end))
        chunk = response.read1(min(65536, MAX_ARCHIVE_BYTES + 1 - len(body)))
        if not chunk:
            break
        body.extend(chunk)
        if len(body) > MAX_ARCHIVE_BYTES:
            raise WebError(_LIMIT, 413)
    if length is not None and len(body) != int(length):
        raise WebError("Incomplete download. Try again.", 502)
    return bytes(body)


def _download(owner, repo, ref, end):
    # No proxy, URL opener, redirect handling, API tokens, or credentials.
    try:
        family, address = _resolve()
        context = ssl.create_default_context()
        with socket.socket(family, socket.SOCK_STREAM) as raw:
            raw.settimeout(remaining(end))
            raw.connect(address)
            raw.settimeout(remaining(end))
            with context.wrap_socket(raw, server_hostname=HOST) as tls:
                conn = http.client.HTTPSConnection(HOST, context=context, timeout=remaining(end))
                conn.sock = tls
                try:
                    conn.request(
                        "GET",
                        f"/{owner}/{repo}/tar.gz/{ref}",
                        headers={"User-Agent": "SpecCone/1.0.0", "Accept-Encoding": "identity"},
                    )
                    tls.settimeout(remaining(end))
                    with conn.getresponse() as response:
                        return _read_response(response, tls, end)
                finally:
                    conn.close()
    except TimeoutError:
        raise WebError("GitHub download timed out. Try a local archive.", 504) from None
    except (OSError, http.client.HTTPException):
        raise WebError("Could not securely reach GitHub. Try a local archive.", 502) from None


def _path(name):
    parts = name.split("/")
    if (
        len(name.encode("utf-8", "replace")) > 768
        or len(parts) > 32
        or "\\" in name
        or ":" in name
        or any(unicodedata.category(c) in {"Cc", "Cf", "Cs"} for c in name)
        or any(
            not p or p in {".", ".."} or p.endswith((" ", ".")) or len(p.encode()) > 240
            for p in parts
        )
    ):
        raise WebError("Unsafe archive path. Use simple relative paths only.")
    return Path(*parts)


def _keep(path):
    # Omit nested archives, project code, binaries, exports, caches and unrelated files.
    return path.suffix in {".lean", ".md", ".tex", ".txt"} or path.name in {
        "speccone.json",
        "lake-manifest.json",
        "lakefile.toml",
        "lean-toolchain",
    }


class _Tree:
    def __init__(self, dest, end):
        self.dest = dest
        self.end = end
        self.count = self.size = self.lines = 0
        self.seen = set()

    def add(self, name, directory, size, read):
        remaining(self.end)
        self.count += 1
        if self.count > MAX_FILES:
            raise WebError("More than 1,500 archive entries. Choose a smaller project.", 413)
        if directory and name.endswith("/"):
            name = name[:-1]
        path = _path(name)
        key = unicodedata.normalize("NFC", name).casefold()
        if key in self.seen:
            raise WebError("Duplicate or conflicting paths in project.")
        self.seen.add(key)
        if size < 0 or (directory and size):
            raise WebError(_BAD_ARCHIVE)
        self.size += size
        if self.size > MAX_EXPANDED_BYTES:
            raise WebError(_LIMIT, 413)
        if directory or not _keep(path):
            return
        data = read(size + 1)
        if len(data) != size:
            raise WebError(_BAD_ARCHIVE)
        if path.suffix == ".lean":
            self.lines += data.count(b"\n") + data.count(b"\r") - data.count(b"\r\n")
            self.lines += int(bool(data) and not data.endswith((b"\r", b"\n")))
            if self.lines > MAX_LEAN_LINES:
                raise WebError("More than 250,000 Lean lines. Choose a smaller project.", 413)
            if b"\0" in data:
                raise WebError("Lean files must contain UTF-8 text.")
        target = self.dest / path
        target.parent.mkdir(parents=True, exist_ok=True)
        with target.open("xb") as out:
            out.write(data)


def _zip(data, tree):
    # Walk the actual central directory before ZipFile allocates a ZipInfo per record.
    pos = data.rfind(b"PK\x05\x06", max(0, len(data) - 65557))
    if pos < 0:
        raise WebError(_BAD_ARCHIVE)
    disk, cd_disk, n, total, size, start, comment = struct.unpack_from("<4H2IH", data, pos + 4)
    if (
        disk
        or cd_disk
        or n != total
        or total > MAX_FILES
        or start + size != pos
        or pos + 22 + comment != len(data)
    ):
        raise WebError(_BAD_ARCHIVE)
    offset = start
    for _ in range(total):
        if data[offset : offset + 4] != b"PK\x01\x02":
            raise WebError(_BAD_ARCHIVE)
        offset += 46 + sum(struct.unpack_from("<3H", data, offset + 28))
    if offset != pos:
        raise WebError(_BAD_ARCHIVE)
    with zipfile.ZipFile(io.BytesIO(data)) as archive:
        for info in archive.infolist():
            kind = stat.S_IFMT(info.external_attr >> 16)
            if (
                info.flag_bits & 1
                or info.compress_type not in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED)
                or info.orig_filename != info.filename
                or kind not in (0, stat.S_IFDIR if info.is_dir() else stat.S_IFREG)
            ):
                raise WebError("Unsupported ZIP entry. Links and special files are blocked.")
            with archive.open(info) as stream:
                tree.add(info.filename, info.is_dir(), info.file_size, stream.read)


def _tar(data, tree):
    if data.startswith(b"\x1f\x8b"):
        # A tar metadata record can itself be a bomb. Bound *all* output before tar parsing.
        with gzip.GzipFile(fileobj=io.BytesIO(data)) as stream:
            data = stream.read(MAX_EXPANDED_BYTES + 1)
        if len(data) > MAX_EXPANDED_BYTES:
            raise WebError(_LIMIT, 413)
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:", errorlevel=2) as archive:
        for member in archive:
            if (
                member.type not in (tarfile.REGTYPE, tarfile.AREGTYPE, tarfile.DIRTYPE)
                or member.sparse is not None
                or member.linkname
            ):
                raise WebError(
                    "Only regular tar files and directories are allowed. Links are blocked."
                )
            tree.add(
                member.name,
                member.isdir(),
                member.size,
                lambda n, item=member: archive.extractfile(item).read(n),
            )


@contextmanager
def extract_archive(data, *, end=None, github=False):
    """Yield a private, short-lived source tree. Caller never chooses a destination."""
    if not isinstance(data, bytes) or not data:
        raise WebError(_BAD_ARCHIVE)
    if len(data) > MAX_ARCHIVE_BYTES:
        raise WebError(_LIMIT, 413)
    end = end if end is not None else time.monotonic() + TIMEOUT
    with tempfile.TemporaryDirectory(prefix="sc-src-") as folder:
        tree = _Tree(Path(folder), end)
        try:
            if data.startswith(b"PK"):
                _zip(data, tree)
            else:
                _tar(data, tree)
        except WebError:
            raise
        except (
            tarfile.TarError,
            zipfile.BadZipFile,
            EOFError,
            OSError,
            RuntimeError,
            ValueError,
            OverflowError,
            struct.error,
            zlib.error,
            IndexError,
        ):
            raise WebError(_BAD_ARCHIVE) from None
        remaining(end)
        if not tree.lines:
            raise WebError("No nonempty Lean sources found in this archive.")
        children = list(tree.dest.iterdir())
        wrapped = len(children) == 1 and children[0].is_dir()
        if github and not wrapped:
            raise WebError("Invalid GitHub archive layout.")
        yield children[0] if wrapped else tree.dest


@contextmanager
def source_copy(source, *, end=None):
    """Local Python API only. The HTTP API never accepts filesystem paths."""
    src = Path(source)
    if src.is_symlink() or not src.is_dir():
        raise WebError("Choose a regular project directory.")
    with tempfile.TemporaryDirectory(prefix="sc-read-") as folder:
        tree = _Tree(Path(folder), end if end is not None else time.monotonic() + TIMEOUT)

        def visit(base):
            with os.scandir(base) as entries:
                for entry in entries:
                    path = Path(entry.path)
                    info = entry.stat(follow_symlinks=False)
                    rel = path.relative_to(src).as_posix()
                    if stat.S_ISDIR(info.st_mode):
                        tree.add(rel, True, 0, None)
                        if entry.name not in {
                            ".git",
                            ".lake",
                            ".venv",
                            "node_modules",
                            "build",
                            "dist",
                        }:
                            visit(path)
                    elif stat.S_ISREG(info.st_mode) and info.st_nlink == 1:

                        def read(n, path=path, info=info):
                            fd = os.open(path, os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0))
                            with os.fdopen(fd, "rb") as infile:
                                if not os.path.samestat(info, os.fstat(fd)):
                                    raise WebError("Source changed during audit.")
                                return infile.read(n)

                        tree.add(rel, False, info.st_size, read)
                    else:
                        raise WebError("Links and special files are not accepted.")

        visit(src)
        if not tree.lines:
            raise WebError("No nonempty Lean sources found.")
        yield tree.dest


@contextmanager
def fetch_github_repo(url, ref=None, *, end=None):
    """One serial audit worker owns the LRU. Never cache private uploads or reports."""
    key = validate_github_url(url, ref)
    now = time.monotonic()
    end = end if end is not None else now + TIMEOUT
    for k, (expiry, _) in list(_CACHE.items()):
        if expiry <= now:
            del _CACHE[k]
    if key in _CACHE:
        _CACHE.move_to_end(key)
        data = _CACHE[key][1]
    else:
        if _COOLDOWN > now:
            raise WebError(_RATE, 429)
        data = _download(*key, end)
    with extract_archive(data, end=end, github=True) as path:
        if key not in _CACHE and len(data) <= CACHE_BYTES:
            while _CACHE and (
                len(_CACHE) >= CACHE_SIZE
                or sum(len(v[1]) for v in _CACHE.values()) + len(data) > CACHE_BYTES
            ):
                _CACHE.popitem(last=False)
            _CACHE[key] = (time.monotonic() + CACHE_TTL, data)
        yield path
