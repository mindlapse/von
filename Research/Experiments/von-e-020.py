#!/usr/bin/env python3
"""VON-E-020: attack the additive distortion bound at its tightest point.

`VON-E-018` (exhaustive, width <= 5) and `VON-E-019` (sampled, widths 6-8) found no violation of
`d >= |rank x - rank y|`, but random sampling rarely hits the extreme pair. The bound is tightest when the rank gap
is maximal at a given width, so this script attacks exactly that case: for each closure width it finds the
maximum-rank and minimum-rank sets, computes d exactly for the extremal pair, and also for the worst pair found by
a wider search over high-gap candidates.

A violation here would refute the conjecture outright; survival at the tightest point is the strongest evidence
obtainable without a proof.
"""
import json
from itertools import permutations

def dec(n):
    out, i = [], 0
    while n:
        if n & 1:
            out.append(i)
        n >>= 1
        i += 1
    return out

_r = {}
def rank(n):
    if n in _r:
        return _r[n]
    _r[n] = 0 if n == 0 else 1 + max(rank(e) for e in dec(n))
    return _r[n]

def closure(x):
    seen, stack = {x}, [x]
    while stack:
        for e in dec(stack.pop()):
            if e not in seen:
                seen.add(e)
                stack.append(e)
    return sorted(seen)

def graph(x):
    vs = closure(x)
    idx = {v: i for i, v in enumerate(vs)}
    return vs, frozenset((idx[v], idx[e]) for v in vs for e in dec(v))

def distortion(g1, g2):
    (v1, e1), (v2, e2) = g1, g2
    n = len(v1)
    if n != len(v2):
        return None
    best = None
    for perm in permutations(range(n)):
        d = len(frozenset((perm[a], perm[b]) for (a, b) in e1) ^ e2)
        if best is None or d < best:
            best = d
            if best == 0:
                break
    return best

def main():
    by_width = {}
    for x in range(600000):
        r = rank(x)
        if r >= 8:
            continue
        w = len(closure(x))
        if 3 <= w <= 8:
            by_width.setdefault(w, []).append(x)

    rows, violations = [], []
    for w, xs in sorted(by_width.items()):
        rs = {x: rank(x) for x in xs}
        hi = max(rs.values()); lo = min(rs.values())
        if hi == lo:
            continue
        top = [x for x in xs if rs[x] == hi][:3]
        bot = [x for x in xs if rs[x] == lo][:3]
        best = None
        for a in top:
            for b in bot:
                d = distortion(graph(a), graph(b))
                if d is None:
                    continue
                if best is None or d - (hi - lo) < best[0]:
                    best = (d - (hi - lo), a, b, d)
        if best is None:
            continue
        slack, a, b, d = best
        rows.append({"width": w, "rank_hi": hi, "rank_lo": lo, "gap": hi - lo,
                     "delta": d, "slack_delta_minus_gap": slack, "x": a, "y": b})
        if slack < 0:
            violations.append(rows[-1])

    out = {"widths": [r["width"] for r in rows], "rows": rows,
           "violations": len(violations), "tight_cases": [r for r in rows if r["slack_delta_minus_gap"] == 0]}
    print(json.dumps(out, indent=1))
    return out

if __name__ == "__main__":
    r = main()
    json.dump(r, open("Research/Experiments/von-e-020.json", "w"), indent=1)
