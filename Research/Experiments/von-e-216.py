"""von-e-216 — does the capacity count collapse to a binomial coefficient?

`VON-C-000420` showed that the geometric condition for two distinct omitted edges to share a chain (non-interleaving level intervals) is necessary but that 77% of
geometrically permitted pairs are realised by no chain — capacity is the substance. This experiment asks whether capacity has a closed form.

The claim. Let `e = (a,b)` and `f = (c,d)` be edges of `levelFull lvl` on a profile, with `lvl b ≤ lvl c` after ordering (the other order is symmetric). A chain of
`r+1` nodes realising both must place `a, b, c, d` with `a,b` adjacent and `c,d` adjacent, so it may additionally use nodes only at levels

    below  `lvl a`,   strictly between `lvl b` and `lvl c`,   above `lvl d`

— and at most one node per level, since a chain's levels are strictly increasing. If those three regions offer `B, M, A` occupied levels, the number of ways to
spend a remaining `s` nodes is `Σ_{i+j+k=s} C(B,i) C(M,j) C(A,k)`, which by Vandermonde is the single binomial

    #chains realising both edges  =  C(B + M + A, s),      s = r + 1 − 4   (or r + 1 − 3 when the pair shares a node, i.e. `b = c`).

"Capacity failure" is then exactly `s > B + M + A`: a binomial coefficient that vanishes.

The experiment brute-forces the count for every pair of omitted edges on four profiles and all rungs, and compares. A mismatch anywhere falsifies the formula; a
uniform agreement makes it a theorem-shaped statement, with Vandermonde the only non-trivial step.
"""

import importlib.util
import itertools
import json
import math
import pathlib

_spec = importlib.util.spec_from_file_location("e208", pathlib.Path(__file__).with_name("von-e-208.py"))
assert _spec is not None and _spec.loader is not None
e208 = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(e208)


def nodes_of(profile):
    return [(h, i) for h, p in enumerate(profile) for i in range(p)]


def full_kids(nodes):
    return {v: frozenset(u for u in nodes if u[0] < v[0]) for v in nodes}


def chains_of_size(fam, size):
    nodes = sorted(fam.keys(), key=lambda x: (x[0], x[1]))
    out = []
    for combo in itertools.combinations(nodes, size):
        seq = sorted(combo, key=lambda x: (x[0], x[1]))
        if len({x[0] for x in seq}) != size:
            continue
        if all(seq[i] in fam[seq[i + 1]] for i in range(size - 1)):
            out.append(tuple(seq))
    return out


def occupied_levels(profile):
    return {h for h in range(len(profile)) if profile[h] > 0}


def predicted(profile, e, f, r):
    """C(B+M+A, s) for the ordered pair of edges, or 0 if their intervals interleave."""
    a, b = e
    c, d = f
    if not (b[0] <= c[0]):
        e, f = f, e
        a, b, c, d = c, d, a, b
    if not (b[0] <= c[0]):
        return 0                      # interleaving: geometry forbids it
    lv = sorted(occupied_levels(profile))
    if b[0] == c[0] and b != c:
        return 0                      # two nodes at one level cannot both be on a chain
    used = {a[0], b[0], c[0], d[0]}
    shared = (b == c)
    below = len([h for h in lv if h < a[0] and h not in used])
    between = 0 if shared else len([h for h in lv if b[0] < h < c[0]])
    above = len([h for h in lv if h > d[0] and h not in used])
    s = (r + 1) - (3 if shared else 4)
    total = below + between + above
    if s < 0 or s > total:
        return 0
    return math.comb(total, s)


def main():
    profiles = [(1, 1, 2, 1, 1), (1, 1, 2, 2, 1), (1, 1, 3, 1), (1, 2, 1, 1, 1)]
    report = []
    for profile in profiles:
        n = len(profile) - 1
        nodes = nodes_of(profile)
        full = full_kids(nodes)
        fams = list(e208.families(profile))
        # every chain of the full family, once
        per_rung = {r: chains_of_size(full, r + 1) for r in range(1, n + 1)}
        for r in range(1, n + 1):
            chains = per_rung[r]
            mismatch = None
            checked = 0
            for f in fams:
                omitted = [(u, v) for v in nodes for u in nodes if u[0] < v[0] and u not in f[v]]
                for e, g in itertools.combinations(omitted, 2):
                    brute = 0
                    for ch in chains:
                        prs = {(ch[i], ch[i + 1]) for i in range(len(ch) - 1)}
                        if e in prs and g in prs:
                            brute += 1
                    pred = predicted(profile, e, g, r)
                    checked += 1
                    if brute != pred and mismatch is None:
                        mismatch = {"rung": r, "pairs": [list(e), list(g)], "brute": brute, "predicted": pred}
                if mismatch is not None:
                    break
            report.append({"profile": list(profile), "rung": r,
                           "families": len(fams), "pairs_checked": checked,
                           "mismatch": mismatch})
    bad = [x for x in report if x["mismatch"] is not None]
    out = {
        "experiment": "von-e-216",
        "question": "is the number of chains realising two ordered omitted edges the binomial C(B+M+A, r+1-4)?",
        "formula": "#chains = C(B + M + A, r + 1 - 4), or C(B + M + A, r + 1 - 3) when the edges share a node",
        "profiles": len(profiles),
        "cells": len(report),
        "cells_with_mismatch": len(bad),
        "report": report,
    }
    pathlib.Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=1) + "\n")
    print(json.dumps({k: v for k, v in out.items() if k != "report"}, indent=1))
    print("first mismatches:", json.dumps(bad[:4], indent=1))


if __name__ == "__main__":
    main()
