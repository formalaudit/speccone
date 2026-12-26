"""Surface checks on conjunctions and selected contract families. No SMT or evaluation."""

from __future__ import annotations

import re
from dataclasses import dataclass, field

from ._source import Decl, Source

_REL = {
    "=": "==",
    "==": "==",
    "!=": "!=",
    "≠": "!=",
    "≤": "<=",
    "≥": ">=",
    "<": "<",
    ">": ">",
    "<=": "<=",
    ">=": ">=",
}
_FLIP = {"<": ">", ">": "<", "<=": ">=", ">=": "<=", "==": "==", "!=": "!="}
_POSSIBLE = {"<": {-1}, ">": {1}, "==": {0}, "!=": {-1, 1}, ">=": {0, 1}, "<=": {-1, 0}}
_WEAK = {
    "||",
    "|||",
    "∨",
    "==>",
    "<==",
    "<==>",
    "→",
    "↔",
    "->",
    "=>",
    "if",
    "match",
    "let",
    "forall",
    "exists",
    "∀",
    "∃",
    "by",
    "fun",
}


def _atoms(s, a, b):
    t = s.words
    while t[a : a + 2] == ["{", ":"] and a in s.pairs and s.pairs[a] < b:
        a = s.pairs[a] + 1
    a, b = s.unwrap(a, b)
    if a >= b:
        return
    top = list(s.top(a, b))
    # A comma separates Verus obligations, except in unparenthesized binders.
    if s.lang == "verus" and not any(t[i] in ("forall", "exists", "choose", "|") for i in top):
        commas = [i for i in top if t[i] == ","]
        if commas:
            for i in commas + [b]:
                yield from _atoms(s, a, i)
                a = i + 1
            return
    if any(t[i] in _WEAK for i in top):
        yield a, b
        return
    cuts = [i for i in top if t[i] in {"&&", "&&&", "∧"}]
    if cuts:
        for i in cuts + [b]:
            yield from _atoms(s, a, i)
            a = i + 1
    else:
        yield a, b


def _term(s, a, b):
    a, b = s.unwrap(a, b)
    ts = s.words[a:b]
    if len(ts) == 1 or (len(ts) == 2 and ts[0] == "-"):
        n = ts[-1].replace("_", "")
        if 0 < len(n) <= 64 and n.isdecimal():
            return int(n) * (-1 if len(ts) == 2 else 1)
    if ts and all(w.isidentifier() if k % 2 == 0 else w == "." for k, w in enumerate(ts)):
        return "".join(ts)
    return None


@dataclass
class _Range:
    """Bounds over mathematical order only. Strict and closed endpoints differ."""

    lo: tuple | None = None
    hi: tuple | None = None
    excluded: dict = field(default_factory=dict)

    def add(self, op, n, loc):
        strict = op in ("<", ">")
        if op == "!=":
            self.excluded[n] = loc
        if op in (">", ">=", "==") and (not self.lo or (n, strict) > self.lo[:2]):
            self.lo = (n, strict, loc)
        if op in ("<", "<=", "==") and (not self.hi or (-n, strict) > (-self.hi[0], self.hi[1])):
            self.hi = (n, strict, loc)
        if self.lo and self.hi:
            low, ls, la = self.lo
            high, hs, ha = self.hi
            if low > high or (low == high and (ls or hs)):
                return [la, ha]
            if low == high and low in self.excluded:
                return [la, ha, self.excluded[low]]
        return []


def _contradiction(s, atoms):
    ranges, pairs, facts = {}, {}, {}
    for a, b in atoms:
        t = s.words
        if t[a:b] == ["false"] or (s.lang == "lean" and t[a:b] == ["False"]):
            return (a, b), [], "literal false"
        if not any(t[i] in _WEAK for i in s.top(a, b)):
            negative = t[a] in ("!", "¬")
            x, y = s.unwrap(a + int(negative), b)
            fact = tuple(t[x:y])
            if (fact, not negative) in facts:
                return (a, b), [facts[fact, not negative]], "a predicate and its negation"
            facts[fact, negative] = (a, b)
        ops = [i for i in s.top(a, b) if t[i] in _REL]
        if len(ops) != 1:
            continue
        i = ops[0]
        left, op, right = _term(s, a, i), _REL[t[i]], _term(s, i + 1, b)
        if left is None or right is None:
            continue
        if op in {"==", "!="}:
            if left in {"true", "false"}:
                left, right = right, left
            if right in {"true", "false"}:
                right = int((right == "true") == (op == "=="))
                op = "=="
        if isinstance(left, int) and isinstance(right, int):
            if (int(left > right) - int(left < right)) not in _POSSIBLE[op]:
                return (a, b), [], "false numeric relation"
            continue
        if isinstance(left, int) or isinstance(right, str) and left > right:
            left, right, op = right, left, _FLIP[op]
        if isinstance(right, int):
            bad = ranges.setdefault(left, _Range()).add(op, right, (a, b))
            if bad:
                return (a, b), sorted(set(bad) - {(a, b)}), "empty interval for " + left
        else:
            key = left, right
            allowed, spans = pairs.get(key, ({0} if left == right else {-1, 0, 1}, []))
            new = allowed & _POSSIBLE[op]
            if not new:
                return (a, b), spans, "incompatible relations on " + left + " and " + right
            if new != allowed:
                pairs[key] = (new, spans + [(a, b)])
    return None


def guards(s: Source, d: Decl):
    def atoms(kind):
        return [span for a, b in d.parts(kind) for span in _atoms(s, a, b)]

    pre = atoms("requires")
    conflict = _contradiction(s, pre)
    if conflict:
        (a, b), other, cause = conflict
        s.emit(
            d,
            1,
            a,
            b,
            "Check whether these input conditions admit any execution.",
            related=other,
            cause=cause,
        )
    post = {tuple(s.words[a:b]): (a, b) for a, b in atoms("ensures")}
    for a, b in pre:
        key = tuple(s.words[a:b])
        if key in post and key not in {("true",), ("True",), ("false",), ("False",)}:
            s.emit(
                d,
                2,
                a,
                b,
                "A premise repeats a conclusion. Check which state each occurrence denotes.",
                related=[post[key]],
                operation="repeated predicate",
            )
            break


def _words(ts):
    return " ".join(
        re.sub(r"([a-z0-9])([A-Z])", r"\1 \2", w).replace("_", " ").lower()
        for w in ts
        if w.isidentifier()
    )


def _equations(s, d):
    """Keep the two sides of each equality together. Ignore reflexive equations."""
    for begin, end in d.parts("ensures"):
        for a, b in _atoms(s, begin, end):
            ops = [i for i in s.top(a, b) if s.words[i] in {"==", "=", "===", "≡", "=~="}]
            if len(ops) != 1:
                continue
            i = ops[0]
            x, y = s.unwrap(a, i)
            u, v = s.unwrap(i + 1, b)
            left, right = s.words[x:y], s.words[u:v]
            if left and right and left != right:
                yield left, right


def missing(s, d, message, absent):
    spots = d.parts("ensures")
    a, b = spots[0] if spots else (d.ident, d.ident + 1)
    s.emit(
        d,
        3,
        a,
        b,
        message,
        missing=absent,
        anchor="existing postcondition" if spots else "declaration name",
    )


def frames(s: Source, d: Decl):
    """A policy for common operation names. These are questions, never entailment claims."""
    if d.kind in {"predicate", "trait", "class", "var", "const", "spec fn", "structure", "axiom"}:
        return
    if s.lang == "lean" and d.kind not in {"lemma", "theorem"}:
        return
    name = _words(d.name.split("."))
    if d.kind in {"theorem", "lemma", "proof fn"}:
        # Auxiliary lemmas routinely prove one fact apiece. Only infer the full
        # contract at a named specification or at an operation itself.
        contract = re.search(
            r"\b(spec|contract|correct|correctness|sound|ensures|postcondition|"
            r"guarantees|preserves|safety|safe|conservation)\b",
            name,
        )
        operation = re.fullmatch(
            r"(?:(?:stable|merge|insertion|quick|heap|key|check|verify|validate|state) )?"
            r"(?:sort|transfer|step|transition|commit|push|pop|insert|remove|update|"
            r"append|reverse|swap|enqueue|dequeue|authenticate|authorize|auth|key|check)",
            name,
        )
        if not (contract or operation):
            return
    terms = [w for a, b in d.parts("ensures") for w in s.words[a:b]]
    post = _words(terms)
    eq = any(w in {"==", "=", "===", "≡", "↔", "<==>"} for w in terms)
    is_sort = re.search(r"\b(sort|sorting|sorted|sorter)\b", name)
    if is_sort or re.search(r"\b(sorted|ordered|pairwise)\b", post):
        absent = []
        if not re.search(r"\b(sorted|ordered|pairwise|nondecreasing|monotone)\b", post) and not (
            "≤" in terms or "<=" in terms
        ):
            absent.append("ordering")
        perm = bool(re.search(r"\b(perm|permutation|permuted|permutes|same elements)\b", post))
        equations = list(_equations(s, d))
        bag = any(
            all(re.search(r"\b(multiset|bag|counts?)\b", _words(side)) for side in sides)
            for sides in equations
        )
        if not (perm or bag):
            absent.append("multiplicity preservation")
            if not any(
                all(
                    "|" in side or re.search(r"\b(len|length|size)\b", _words(side))
                    for side in sides
                )
                for sides in equations
            ):
                absent.append("length preservation")
        if "stable" in name and not re.search(
            r"\b(stable(?! sort\b)|stability|ties|relative order)\b", post
        ):
            absent.append("equal-key order")
        if absent:
            missing(s, d, "Check the sort contract against input records, including ties.", absent)
    elif re.search(
        r"\b(transfer|send funds|move funds|payment|pay|withdraw|deposit|ledger|conservation)\b",
        name,
    ):
        conserved = re.search(r"\b(conserv\w*|preserves? supply|same total)\b", post)
        balanced = any(
            all("+" in side or re.search(r"\b(total|supply|sum)\b", _words(side)) for side in sides)
            for sides in _equations(s, d)
        )
        if not conserved and not balanced:
            missing(
                s, d, "Check the balance equation across the transition.", ["value conservation"]
            )
    elif re.search(
        r"\b(auth|authorize|authorise|authenticate|login|verify key|check key|key check|validate key|check access)\b",
        name,
    ):
        credential = re.search(
            r"\b(authorized|authorised|authenticated|matches|valid|accepts|permitted|allowed)\b",
            post,
        )
        relation = any(w in {"==", "=", "==="} for w in terms)
        if not (
            credential
            or (
                relation
                and (
                    any(w in {"==>", "→", "->", "↔", "<==>"} for w in terms)
                    or sum(w in {"==", "=", "==="} for w in terms) >= 2
                    or s.lang == "lean"
                    and d.parts("requires")
                )
            )
        ):
            missing(
                s,
                d,
                "Check that acceptance entails the required credential relation.",
                ["acceptance soundness"],
            )
    elif re.search(r"\b(step|transition|commit|advance|consensus|apply event)\b", name):
        if not re.search(
            r"\b(inv|invariant|safe|safety|agreement|agrees|valid|preserv\w*|frame|unchanged|conserv\w*)\b",
            post,
        ) and not (eq and ("old" in post or "@" in terms)):
            missing(
                s,
                d,
                "Check the invariant and frame of the successor state.",
                ["state preservation"],
            )
    elif re.search(
        r"\b(push|pop|enqueue|dequeue|append|insert|remove|swap|reverse|update)\b", name
    ):
        indexed = eq and ("forall" in terms or "∀" in terms) and terms.count("[") >= 2
        if (
            not re.search(
                r"\b(preserv\w*|unchanged|frame|multiset|perm|permutation|prefix|suffix|subrange|contents)\b",
                post,
            )
            and not (
                eq
                and ("@" in terms or ".." in terms or "old" in post)
                and not re.search(r"\b(len|length|size)\b", post)
            )
            and not indexed
        ):
            missing(
                s,
                d,
                "Check how the previous contents constrain the updated collection.",
                ["collection frame"],
            )
