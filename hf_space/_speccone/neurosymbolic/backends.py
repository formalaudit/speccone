"""One request in / one JSON object out. Network and CLI execution are explicit opt-ins."""

from __future__ import annotations

import math
import os
import re
import subprocess
import urllib.request
from dataclasses import dataclass, field
from typing import Protocol

from .protocol import SCHEMAS, Invalid, canonical, decode, digest, request, validate


@dataclass
class Reply:
    raw: str
    input_tokens: int | None = None
    output_tokens: int | None = None


class Backend(Protocol):
    name: str

    def complete(self, req: dict, limit: int) -> Reply: ...


class Replay:
    """Map digest(request) to decoded responses, or consume a scripted test sequence."""

    name = "offline-replay"

    def __init__(self, tape):
        self.tape = tape
        self.calls = []

    def complete(self, req, limit):
        i = len(self.calls)
        self.calls.append(req)
        if isinstance(self.tape, list):
            if i >= len(self.tape) or self.tape[i][0] != req["stage"]:
                raise Invalid("missing or misordered replay stage")
            answer = self.tape[i][1]
        else:
            key = digest(req)
            if key not in self.tape:
                raise Invalid(f"missing replay {key}")
            answer = self.tape[key]
        return Reply(canonical(answer))


class LocalCLI:
    name = "local-cli"

    def __init__(self, argv, timeout=120):
        if not isinstance(argv, list) or not argv or not all(isinstance(a, str) for a in argv):
            raise Invalid("supply a trusted executable and argv array")
        self.argv, self.timeout = argv, timeout

    def complete(self, req, limit):
        env = {k: os.environ[k] for k in ("PATH", "HOME", "LANG", "TMPDIR") if k in os.environ}
        env["OMP_NUM_THREADS"] = "1"
        run = subprocess.run(
            self.argv,
            text=True,
            input=canonical(dict(req, max_output_tokens=limit)),
            shell=False,
            check=False,
            env=env,
            capture_output=True,
            timeout=self.timeout,
        )
        if run.returncode:
            raise Invalid(f"local provider exit {run.returncode}")
        return Reply(run.stdout)


class Hosted:
    KEYS = {
        "openai": "OPENAI_API_KEY",
        "anthropic": "ANTHROPIC_API_KEY",
        "gemini": "GEMINI_API_KEY",
    }

    def __init__(self, provider, model, *, allow_network=False, timeout=120):
        if provider not in self.KEYS or not re.fullmatch(r"[\w.:-]+", model):
            raise Invalid("unknown provider or invalid model")
        self.provider, self.model = provider, model
        self.name = provider + "/" + model
        self.allow_network, self.timeout = allow_network, timeout

    def _wire(self, req, limit, key):
        sys, usr = req["system"], req["user"]
        messages = [{"role": "user", "content": usr}]
        if self.provider == "openai":
            data = dict(
                model=self.model,
                messages=[dict(role="system", content=sys), *messages],
                max_completion_tokens=limit,
                response_format={"type": "json_object"},
            )
            return (
                "https://api.openai.com/v1/chat/completions",
                {"Authorization": "Bearer " + key},
                data,
            )
        if self.provider == "anthropic":
            data = dict(model=self.model, system=sys, messages=messages, max_tokens=limit)
            return (
                "https://api.anthropic.com/v1/messages",
                {"x-api-key": key, "anthropic-version": "2023-06-01"},
                data,
            )
        data = {
            "systemInstruction": {"parts": [{"text": sys}]},
            "contents": [{"role": "user", "parts": [{"text": usr}]}],
            "generationConfig": {"responseMimeType": "application/json", "maxOutputTokens": limit},
        }
        url = (
            f"https://generativelanguage.googleapis.com/v1beta/models/{self.model}:generateContent"
        )
        return url, {"x-goog-api-key": key}, data

    def _unpack(self, data):
        if self.provider == "openai":
            u = data["usage"]
            return Reply(
                data["choices"][0]["message"]["content"], u["prompt_tokens"], u["completion_tokens"]
            )
        if self.provider == "anthropic":
            u = data["usage"]
            return Reply(
                "".join(b["text"] for b in data["content"] if b["type"] == "text"),
                sum(
                    u.get(k, 0)
                    for k in (
                        "input_tokens",
                        "cache_creation_input_tokens",
                        "cache_read_input_tokens",
                    )
                ),
                u["output_tokens"],
            )
        u = data["usageMetadata"]
        text = "".join(
            b["text"] for b in data["candidates"][0]["content"]["parts"] if not b.get("thought")
        )
        return Reply(text, u["promptTokenCount"], u["totalTokenCount"] - u["promptTokenCount"])

    def complete(self, req, limit):
        if not self.allow_network:
            raise Invalid("hosted audit requires explicit network opt-in")
        key = os.environ.get(self.KEYS[self.provider])
        if not key:
            raise Invalid("missing " + self.KEYS[self.provider])
        url, headers, body = self._wire(req, limit, key)
        headers["Content-Type"] = "application/json"
        call = urllib.request.Request(url, data=canonical(body).encode(), headers=headers)
        with urllib.request.urlopen(call, timeout=self.timeout) as r:
            return self._unpack(decode(r.read(8_000_000)))


def estimate(s):
    return max(1, math.ceil(len(s.encode()) / 3))


@dataclass
class Budget:
    total: int = 200000
    per_response: int = 4096
    prices: tuple[float, float] | None = None  # USD per million input / output tokens
    input: int = 0
    output: int = 0
    calls: list = field(default_factory=list)

    def __post_init__(self):
        if self.total < 1 or self.per_response < 1:
            raise Invalid("non-positive budget")
        if self.prices is not None and (
            len(self.prices) != 2 or any(x < 0 or not math.isfinite(x) for x in self.prices)
        ):
            raise Invalid("invalid rate card")

    @property
    def used(self):
        return self.input + self.output

    def report(self):
        usd = (
            None
            if self.prices is None
            else (self.input * self.prices[0] + self.output * self.prices[1]) / 1e6
        )
        return {
            "input": self.input,
            "output": self.output,
            "tokens": self.used,
            "usd": usd,
            "estimated": any(c["estimated"] for c in self.calls),
            "calls": self.calls.copy(),
        }

    def ask(self, backend, stage, data):
        req = request(stage, data)
        prompt_size = estimate(canonical(req))
        reserve = len(canonical(req).encode()) + 64 if isinstance(backend, Hosted) else prompt_size
        if self.used + reserve + self.per_response > self.total:
            raise Invalid("insufficient token budget before " + stage)
        reply = backend.complete(req, self.per_response)
        estimated = reply.input_tokens is None or reply.output_tokens is None
        inp = prompt_size if reply.input_tokens is None else reply.input_tokens
        out = estimate(reply.raw) if reply.output_tokens is None else reply.output_tokens
        if any(type(n) is not int or n < 0 for n in (inp, out)):
            raise Invalid("invalid usage")
        self.input += inp
        self.output += out
        self.calls.append(
            dict(
                stage=stage,
                request=digest(req),
                backend=backend.name,
                input=inp,
                output=out,
                estimated=estimated,
            )
        )
        if self.used > self.total or out > self.per_response:
            raise Invalid("token budget exceeded on " + stage)
        value = decode(reply.raw)
        validate(value, SCHEMAS[stage])
        return value
