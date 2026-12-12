#!/usr/bin/env python3
"""VON-E-018: distortion between membership graphs of equal width.

`VON-E-017` showed that isomorphic membership graphs force equal sets, so the exact arrow is vacuous.  The
quantitative replacement is the *distortion*

    d(x, y) = min over bijections s : tc x ~ tc y of
              |E(tc x) Δ E(tc y) under s|

i.e. the minimum number of membership edges a bijection has to get wrong.  d(x,y) = 0 iff x = y.

This script computes d exactly for all pairs of sets below the rank window with equal width, and tests three
candidate lower bounds:

    (a) d >= |rank x - rank y|                     (rank gap)
    (b) d >= L1 distance of the height profiles    (height histogram)
    (c) d >= 2 * |rank x - rank y|                 (sharpened rank gap)

Any pair violating a candidate kills it.  The minimum d for each (rank x, rank y) pair is reported so the shape of
the true bound is visible.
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
    edges = frozenset((idx[v], idx[e]) for v in vs for e in dec(v))
    heights = [0] * len(vs)
    for v in sorted(vs, key=rank):
        heights[idx[v]] = rank(v)
    return vs, edges, heights

def distortion(g1, g2):
    (v1, e1, h1), (v2, e2, h2) = g1, g2
    n = len(v1)
    if n != len(v2):
        return None
    best = None
    for perm in permutations(range(n)):
        mapped = frozenset((perm[a], perm[b]) for (a, b) in e1)
        d = len(mapped ^ e2)
        if best is None or d < best:
            best = d
            if best == 0:
                break
    return best

def main():
    sets = [x for x in range(200000) if rank(x) < 5]
    by_width = {}
    for x in sets:
        vs = closure(x)
        if len(vs) <= 5:                      # keep the permutation search bounded (<= 120)
            by_width.setdefault(len(vs), []).append(x)

    mins, viol = {}, {"a": [], "b": [], "c": []}
    for w, xs in by_width.items():
        gs = {x: graph(x) for x in xs}
        for i, x in enumerate(xs):
            for y in xs[i:]:
                d = distortion(gs[x], gs[y])
                if d is None:
                    continue
                rk = abs(rank(x) - rank(y))
                hp = sum(abs(a - b) for a, b in zip(sorted(gs[x][2]), sorted(gs[y][2])))
                key = f"{min(rank(x), rank(y))}-{max(rank(x), rank(y))}"
                mins[key] = min(mins.get(key, 10**9), d)
                if d < rk:
                    viol["a"].append((x, y, d, rk))
                if d < hp:
                    viol["b"].append((x, y, d, hp))
                if d < 2 * rk:
                    viol["c"].append((x, y, d, 2 * rk))

    r = {
        "sets_below_rank_5": len(sets),
        "widths_considered": sorted(by_width),
        "min_distortion_by_rank_pair": dict(sorted(mins.items())),
        "violations_rank_gap": len(viol["a"]), "example_a": viol["a"][:3],
        "violations_height_L1": len(viol["b"]), "example_b": viol["b"][:3],
        "violations_two_rank_gap": len(viol["c"]), "example_c": viol["c"][:3],
    }
    print(json.dumps(r, indent=1))
    return r

if __name__ == "__main__":
    r = main()
    json.dump(r, open("Research/Experiments/von-e-018.json", "w"), indent=1)
