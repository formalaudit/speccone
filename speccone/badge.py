"""Deterministic SVG badges. A static scan never earns a semantic pass badge."""

from __future__ import annotations

import argparse
from html import escape


def badge(count, *, static=False):
    if type(count) is not int or count < 0:
        raise ValueError("a non-negative integer is required")
    label = "SpecCone"
    if static:
        message = f"{count} to review" if count else "static scan clear"
        color = "#9c5405" if count else "#176275"
    else:
        message = f"{count} P0 BLOCKED" if count else "0 P0 Spec-Drift"
        color = "#b62b43" if count else "#087556"
    w = max(86, 7 * len(message) + 19)
    width = 119 + w
    title = escape(label + " | " + message)
    return f'''<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="24" viewBox="0 0 {width} 24" role="img" aria-label="{title}">
<title>{title}</title>
<clipPath id="corners"><rect width="{width}" height="24" rx="5"/></clipPath>
<g clip-path="url(#corners)"><path fill="#192638" d="M0 0h119v24H0z"/><path fill="{color}" d="M119 0h{w}v24H119z"/></g>
<path fill="none" stroke="#86e7cc" stroke-width="1.6" stroke-linejoin="round" d="m8 8 6-3 6 3v6l-6 5-6-5z m3 3 3 3 4-5"/>
<g fill="white" font-family="Verdana,DejaVu Sans,sans-serif" font-size="11" text-anchor="middle">
<text x="68" y="16">{label}</text><text x="{119 + w / 2}" y="16">{message}</text></g></svg>'''


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("count", type=int)
    parser.add_argument("--static", action="store_true")
    args = parser.parse_args()
    print(badge(args.count, static=args.static))
