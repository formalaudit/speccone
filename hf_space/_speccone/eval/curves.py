"""Standalone SVG projections of the cost frontier, using ordinary linear axes."""

from html import escape

from .metrics import pareto

COLORS = ("#0c6755", "#bd3c51", "#5a4ea4", "#17669a", "#a95509", "#142d41")


def render_curves(results, *, title, score="f1"):
    frontiers = pareto(results, score)
    names = sorted(results)
    height = 494 + 26 * ((len(names) + 2) // 3)
    out = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="1160" height="{height}" '
        f'viewBox="0 0 1160 {height}" role="img" aria-label="{escape(title)}">',
        '<rect width="100%" height="100%" fill="#f3f6f6"/>',
        '<g font-family="system-ui,sans-serif" fill="#17364b">',
        f'<text x="32" y="44" font-size="24" font-weight="bold">{escape(title)}</text>',
        f'<text x="32" y="73" font-size="14">Repository {escape(score)} vs cost per 50,000 lines of Lean. '
        "Lines connect nondominated settings. Missing costs are omitted.</text>",
    ]
    for i, axis in enumerate(("usd", "tokens", "seconds")):
        left, bottom = 72 + i * 378, 396
        points = [
            (r["per_50k"][axis], r["repo"][score], j)
            for j, r in enumerate(results[n] for n in names)
            if r["per_50k"][axis] is not None
        ]
        xmax = max((x for x, _, _ in points), default=0) or 1

        def xy(x, y, left=left, xmax=xmax, bottom=bottom):
            return f"{left + 280 * x / xmax:.2f}", f"{bottom - 240 * y:.2f}"

        out.extend(
            [
                f'<rect x="{left - 44}" y="100" width="350" height="348" fill="white" rx="12"/>',
                f'<text x="{left}" y="131" font-size="15" font-weight="bold">{axis.upper()}</text>',
            ]
        )
        for tick in (0, 0.25, 0.5, 0.75, 1):
            x, y = xy(tick * xmax, tick)
            out.append(f'<path d="M{left} {y}h280" stroke="#d7e4ed"/>')
            out.append(
                f'<text x="{left - 9}" y="{float(y) + 4}" text-anchor="end" font-size="11">{tick:g}</text>'
            )
            if tick in (0, 0.5, 1):
                out.append(
                    f'<text x="{x}" y="425" text-anchor="middle" font-size="11">{tick * xmax:.3g}</text>'
                )
        line = " ".join(",".join(xy(p["cost"], p["score"])) for p in frontiers[axis])
        if line:
            out.append(f'<polyline points="{line}" fill="none" stroke="#2d7a6c" stroke-width="2"/>')
        else:
            out.append(f'<text x="{left}" y="272" font-size="13">No costs supplied</text>')
        coincident = {}
        for x, y, j in points:
            coincident.setdefault((x, y), []).append(j)
        for (x, y), indices in coincident.items():
            cx, cy = xy(x, y)
            for k, j in enumerate(indices):
                out.append(
                    f'<circle cx="{cx}" cy="{cy}" r="{5 + 2 * (len(indices) - k - 1)}" stroke="white" '
                    f'fill="{COLORS[j % 6]}"><title>{escape(names[j])} · {x:.5g}, {y:.3f}</title></circle>'
                )
    for i, name in enumerate(names):
        x, y = 43 + i % 3 * 378, 483 + (i // 3) * 26
        out.append(
            f'<circle cx="{x}" cy="{y - 5}" r="6" fill="{COLORS[i % 6]}"/>'
            f'<text x="{x + 14}" y="{y}" font-size="14">{escape(name)}</text>'
        )
    return "".join(out) + "</g></svg>"
