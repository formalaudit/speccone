"""Conservative deterministic probes for exact fragments of a cone.

An instance separates two formal properties. Only the defense can relate that
separation to a particular manuscript. These proposals never count as verdicts.
"""

from __future__ import annotations

import re

from .protocol import generate_example, mask_lean


def finite_separation(relation, domain, choices):
    """First adaptive response table if no constant response works."""
    if not domain or not choices:
        return None
    table = {x: [y for y in choices if relation(x, y)] for x in domain}
    if not all(table.values()) or set.intersection(*(set(ys) for ys in table.values())):
        return None
    return [(x, ys[0]) for x, ys in table.items()]


BOOL = re.compile(r"∀\s*(\w+)\s*:\s*Bool\s*,\s*∃\s*(\w+)\s*:\s*Bool\s*,\s*\2\s*=\s*\1")
SIMPLE = re.compile(r"(?:def|abbrev)\s+[\w.']+\s*:\s*Prop\s*:=\s*(.*)")
ZERO = re.compile(r"∀\s*\w+\s*:\s*Fin\s+0\s*,\s*False")


def proposals(cone):
    out = []
    for n in cone:
        text = " ".join(mask_lean(n["code"]).split())
        symbol = n["id"]
        if not re.fullmatch(r"[\w.']+", symbol):
            continue
        decl = SIMPLE.fullmatch(text)
        if not decl or symbol.rsplit(".", 1)[-1] not in text.split(":", 1)[0].split():
            continue
        rhs = decl[1]
        if BOOL.fullmatch(rhs):
            table = finite_separation(lambda x, y: y == x, (False, True), (False, True))
            goal = symbol + " ∧ ¬ ∃ y : Bool, ∀ x : Bool, y = x"
            proof = """by
  refine ⟨fun x => ⟨x, rfl⟩, ?_⟩
  rintro ⟨y, h⟩
  have e : false = true := (h false).symm.trans (h true)
  cases e"""
            instance = "offline responses " + str(table) + ", no simultaneous output"
        elif ZERO.fullmatch(rhs):
            goal = symbol + " ∧ ¬ Nonempty (Fin 0)"
            proof = "by\n  exact ⟨fun i => Fin.elim0 i, fun ⟨i⟩ => Fin.elim0 i⟩"
            instance = "empty input type"
        elif rhs == "False":
            goal = f"({symbol} = False) ∧ ¬ {symbol}"
            proof = "by\n  exact ⟨rfl, fun h => h⟩"
            instance = "reflexive readback can coexist with falsity"
        elif rhs == "True":
            goal = f"{symbol} ∧ ¬ ({symbol} → False)"
            proof = "by\n  exact ⟨True.intro, fun h => h True.intro⟩"
            instance = "unconditional truth, compare against the actual claim"
        else:
            continue
        out.append(
            {
                "node": symbol,
                "instance": instance,
                "example_in_scope": generate_example([], goal, proof, symbol),
            }
        )
    return out
