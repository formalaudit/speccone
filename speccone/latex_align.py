"""Conservative line-preserving TeX environment extraction and name alignment."""

from __future__ import annotations

import re
from collections import defaultdict
from pathlib import Path

from .canonical import sha
from .parser import Project, excluded_path

KINDS = r"theorem|lemma|proposition|corollary|thm|lem|prop|cor"
ENV = re.compile(r"\\(begin|end)\s*\{\s*(" + KINDS + r")(\*?)\s*\}")
LABEL = re.compile(r"\\label\s*\{([^{}]+)\}")
TEX_QUANT = re.compile(
    r"\\forall\b|∀|\bfor (?:every|each|all|any)\b|\\exists\b|∃|"
    r"\bthere (?:exists?|is|are)\b",
    re.IGNORECASE,
)
KEYWORDS = re.compile(
    r"\b(?:convex(?:ity)?|bod(?:y|ies)|euclidean|volume|measure|metric|compact|"
    r"probability|random(?:ized)?|distribution|oracle|quer(?:y|ies)|algorithm|"
    r"width|depth|complexity|graph|hypergraph|coloring|matching|degree|matrix|"
    r"group|field|algebra(?:ic)?|integral|smooth|billiards?|curvature|manifold|"
    r"bound(?:ed)?|minimi[sz]\w*|maximi[sz]\w*|polynomial|prime|entropy|dimension)\b",
    re.IGNORECASE,
)


def _blank(m):
    return re.sub("[^\n]", " ", m[0])


def _clean(tex):
    tex = re.sub(
        r"\\begin\{(verbatim\*?|lstlisting|comment|minted)\}.*?\\end\{\1\}"
        r"|\\verb\*?([^\w\s]).*?\2",
        _blank,
        tex,
        flags=re.DOTALL,
    )
    return re.sub(r"(?<!\\)(?:\\\\)*%[^\n]*", _blank, tex)


# Only infer counters for explicitly declared conventional amsthm forms.
# A document can override any of these in macros, so this is a hint.
def _numbers(text):
    decl = re.compile(r"\\newtheorem\s*\{(\w+)\}\s*(?:\[(\w+)\])?\s*\{[^{}]+\}(?:\[(\w+)\])?")
    groups, per_section = {}, set()
    for match in decl.finditer(text):
        env, shared, reset = match.groups()
        if reset and reset != "section":
            continue
        groups[env] = shared or env
        if reset == "section":
            per_section.add(env)
    counts = defaultdict(int)
    section, appendix = 0, False
    numbers = {}
    events = re.compile(
        r"\\appendix\b|\\section\s*(?=[\[{])|\\begin\s*\{(\w+)\}|"
        r"\\setcounter\s*\{(\w+)\}\s*\{(\d+)\}"
    )
    for event in events.finditer(text):
        name, counter, value = event.groups()
        if counter:
            if counter == "section":
                section = int(value)
            else:
                counts[counter] = int(value)
        elif name in groups:
            key = groups[name]
            counts[key] += 1
            prefix = chr(64 + section) if appendix and 1 <= section <= 26 else str(section)
            numbers[event.start()] = (prefix + "." if key in per_section else "") + str(counts[key])
        elif event[0].startswith("\\appendix"):
            appendix, section = True, 0
        elif event[0].startswith("\\section"):
            section += 1
            for group in per_section:
                counts[group] = 0
    return numbers


def _doc_candidates(project):
    """Evidence that a docstring refers to a gate with an actual theorem candidate."""
    refs = defaultdict(set)
    for d in project.decls.values():
        if (
            not d.theorem
            or d.private
            or re.fullmatch(r"(?:by\s+)?(?:exact\s+)?(?:rfl|Iff.rfl|Eq.refl.*)", d.body.strip())
        ):
            continue
        refs[d.name].add(d.name)
        for name in d.type_deps:
            if project.decls[name].type == "Prop":
                refs[name].add(d.name)
    headings = defaultdict(set)
    for name, candidates in refs.items():
        doc = project.decls[name].doc
        if not doc:
            continue
        head = " ".join(doc.split()).split("):", 1)[0][:240]
        for m in re.finditer(
            r"\b(Theorem|Proposition|Lemma|Corollary|Lemmas|Theorems)\s+"
            r"([A-Z\d]+(?:\.\d+)*(?:\s*(?:&|and)\s*\d+(?:\.\d+)*)*)",
            head,
        ):
            for number in re.split(r"\s*(?:&|and)\s*", m[2]):
                headings[(m[1].lower().rstrip("s"), number)].update(candidates)
    return headings


def extract_claims(tex: str, file="main.tex") -> list[dict]:
    """Extract claims from a TeX string. No macro expansion or file inclusion."""
    text = _clean(tex)
    stack, claims = [], []
    numbers = _numbers(text)
    for m in ENV.finditer(text):
        if m[1] == "begin":
            stack.append(m)
            continue
        if not stack or stack[-1].groups()[1:] != m.groups()[1:]:
            raise ValueError(f"Unmatched TeX end at line {1 + text.count(chr(10), 0, m.start())}")
        begin = stack.pop()
        contents = text[begin.end() : m.start()]
        title = re.match(r"\s*\[([^\]]*)\]", contents)
        labels = LABEL.findall(contents)
        start = 1 + text.count("\n", 0, begin.start())
        end = 1 + text.count("\n", 0, m.end())
        quant = [
            "∀" if q[0].lower().startswith(("for ", "\\forall", "∀")) else "∃"
            for q in TEX_QUANT.finditer(contents)
        ]
        claims.append(
            {
                "id": labels[0] if labels else f"{begin[2]}@{start}",
                "file": file,
                "kind": begin[2],
                "number_hint": numbers.get(begin.start()),
                "doc_hash": sha(tex.encode()),
                "span_byte_start": len(tex[: begin.start()].encode()),
                "span_byte_end": len(tex[: m.end()].encode()),
                "quote": tex[begin.start() : m.end()],
                "start_line": start,
                "end_line": end,
                "label": labels[0] if labels else None,
                "labels": labels,
                "title": title[1] if title else "",
                "text": contents.strip(),
                "keywords": sorted({x.lower() for x in KEYWORDS.findall(contents)}),
                "quantifiers": quant,
            }
        )
    if stack:
        raise ValueError("Unclosed TeX claim environment")
    return sorted(claims, key=lambda c: c["start_line"])


def _key(name):
    name = re.sub(
        r"^(?:(?:spec[_-]?)?gate\d*|checked|mainTheorem|theorem|lemma|"
        r"proposition|corollary|thm|lem|prop|cor)[_:-]+",
        "",
        name,
        flags=re.IGNORECASE,
    )
    name = re.sub(
        r"^(?:Theorem|Lemma|Proposition|Corollary|Thm|Lem|Prop|Cor|thm|lem|prop|cor)(?=[A-Z0-9])",
        "",
        name,
    )
    return re.sub(r"[\W_]", "", name.casefold())


def align(path: str | Path, project: Project) -> list[dict]:
    source = Path(path)
    if excluded_path(source):
        raise ValueError("Excluded TeX path")
    claims = extract_claims(source.read_bytes().decode("utf-8"), source.name)
    by_name = defaultdict(list)
    headings = _doc_candidates(project)
    for n, d in project.decls.items():
        if d.theorem and not d.private:
            by_name[_key(n.split(".")[-1])].append(d)
    for claim in claims:
        words = claim["labels"] + [x.split(":", 1)[-1] for x in claim["labels"]] + [claim["title"]]
        keys = {_key(w) for w in words if w}
        candidates = {d.name: d for k in keys if k for d in by_name[k]}
        explicit = re.findall(r"\\(?:lean|texttt)\s*\{([^{}]+)\}", claim["text"])
        direct = {}
        for arg in explicit:
            for name in arg.replace(r"\_", "_").split(","):
                d = project.decls.get(name.strip())
                if d and d.theorem and not d.private:
                    direct[d.name] = d
        if direct:
            candidates = direct
        kind = {"thm": "theorem", "lem": "lemma", "prop": "proposition", "cor": "corollary"}.get(
            claim["kind"], claim["kind"]
        )
        links = headings.get((kind, claim["number_hint"]), set())
        claim["documented_candidates"] = sorted(links)
        if not candidates and links:
            claim["candidates"] = sorted(links)
            claim["match_basis"] = "numbered_docstring"
            claim["status"] = "documented_candidate"
            continue
        claim["match_basis"] = (
            "explicit_reference" if direct else "label_or_title" if candidates else None
        )
        claim["candidates"] = sorted(candidates)
        if len(candidates) == 1:
            d = next(iter(candidates.values()))
            claim["status"] = (
                "readback_only"
                if re.fullmatch(
                    r"(?:by\s+)?(?:exact\s+)?"
                    r"(?:rfl|Iff.rfl|Eq.refl(?:\s+.*)?)",
                    d.body.strip(),
                )
                else "name_match"
            )
        else:
            claim["status"] = "ambiguous" if candidates else "unmatched"
    for claim in claims:
        claim["mapping"] = "candidate" if claim["status"] == "name_match" else "unresolved_mapping"
        claim["shared_group"] = ""
    return claims
