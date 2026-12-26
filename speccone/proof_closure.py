"""Content identities for finite dependency graphs, including cycles and gaps."""

from .canonical import digest


def source_closure(project, root, members=None):
    # Hash the labelled adjacency table as a whole. There is no recursion
    # cutoff and the order of traversal within a mutual block is immaterial.
    graph = {}
    for name in members if members is not None else project.cone(root):
        d = project.decls[name]
        graph[name] = (
            d.kind,
            d.signature,
            d.body,
            d.source,
            project.section_context(d),
            sorted(d.type_deps),
            sorted(d.value_deps),
            project.modules[d.file].imports,
        )
        # Imported library declarations may be absent from the source graph.
        if d.opens or d.aliases:
            graph[name] += (d.opens, d.aliases)
        if project.instances and name in project.instances.bindings:
            graph[name] += (
                [
                    (b["target"], b["status"], b["candidates"])
                    for b in project.instances.bindings[name]
                ],
            )
    return digest(["source-proof/1", root, graph])


def export_closure(ir, root):
    graph = {}
    gaps = {}
    for name in ir.proof_closure(root):
        if name not in ir.decls:
            gaps[name] = "missing declaration"
            continue
        d = ir.decls[name]
        if name in ir.frontier:
            gaps[name] = ir.frontier[name]
        if d.kind in ("thm", "def", "opaque") and d.value is None:
            gaps[name] = "missing value"
        if name not in ir._member_hashes:
            ir._member_hashes[name] = digest(
                (
                    d.kind,
                    d.universes,
                    d.unsafe,
                    d.params,
                    d.fields,
                    d.induct,
                    d.constructors,
                    d.branches,
                    d.minors,
                    d.motives,
                    d.indices,
                    ir.term_digest(d.type),
                    ir.term_digest(d.value),
                    [ir.term_digest(i) for i in d.rules],
                    sorted(ir.refs(name, "type")),
                    sorted(ir.refs(name, "value")),
                )
            )
        graph[name] = ir._member_hashes[name]
    return digest(["export-proof/1", root, graph, gaps]), gaps
