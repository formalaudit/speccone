"""Content IDs. UTF-16 property ordering, shortest binary64 decimals, strict JSON."""

from __future__ import annotations

import hashlib
import json
import math
from decimal import Decimal
from pathlib import Path

POLICY = json.loads(Path(__file__).with_name("policy.json").read_text(encoding="utf-8"))


def unique(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("duplicate JSON key")
    return obj


def reject(value):
    raise ValueError(f"non-finite JSON number: {value}")


def loads(raw):
    obj = json.loads(raw, object_pairs_hook=unique, parse_constant=reject)
    canonical(obj)  # also reject overflow and unpaired surrogates
    return obj


def canonical(value):
    if isinstance(value, dict):
        if any(type(k) is not str for k in value):
            raise ValueError("object keys must be strings")
        return (
            "{"
            + ",".join(
                canonical(k) + ":" + canonical(value[k])
                for k in sorted(value, key=lambda k: k.encode("utf-16-be"))
            )
            + "}"
        )
    if isinstance(value, (list, tuple)):
        return "[" + ",".join(map(canonical, value)) + "]"
    if type(value) is float:
        if not math.isfinite(value):
            reject(value)
        if not value:
            return "0"
        if 1e-6 <= abs(value) < 1e21:
            return format(Decimal(repr(value)), "f").removesuffix(".0")
        mantissa, exponent = repr(value).split("e")
        return mantissa + "e" + format(int(exponent), "+d")
    if type(value) is int and abs(value) >= 2**53:
        value = str(value)
    if isinstance(value, str):
        value.encode("utf-8")
    return json.dumps(value, ensure_ascii=False, allow_nan=False)


def sha(data: bytes):
    return hashlib.sha256(data).hexdigest()


def file_hash(path):
    hasher = hashlib.sha256()
    with open(path, "rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            hasher.update(chunk)
    return hasher.hexdigest()


def digest(value):
    return sha(canonical(value).encode())


def identity(kind, **fields):
    keys = POLICY["keys"][kind]
    if set(fields) != set(keys):
        raise ValueError(f"expected {keys}")
    return digest(fields)
