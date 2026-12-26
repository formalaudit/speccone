"""Load an auditor-owned target separately. A payload can contain proof text only."""

from .canonical import digest, loads
from .contracts import Contract, ProtectedTarget, replay
from .parser import excluded_path


def check_payload(target_file, bundle, *, checker=None):
    """Only an audit-controlled process can provide an independent checker."""
    if excluded_path(target_file) or excluded_path(bundle):
        raise ValueError("excluded replay file")
    frozen = loads(target_file.read_bytes())
    raw = loads(bundle.read_bytes())
    if (
        not isinstance(raw, dict)
        or set(raw) != {"schema", "target_sha256", "proof_body"}
        or raw["schema"] != "speccone.replay/1"
        or raw["target_sha256"] != digest(frozen)
        or not isinstance(raw["proof_body"], str)
    ):
        raise ValueError("misbound or invalid proof payload")
    contract = Contract(**frozen.pop("contract"))
    target = ProtectedTarget(contract=contract, **frozen)
    return replay(target, raw["proof_body"].encode("utf-8"), checker)
