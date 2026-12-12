#!/usr/bin/env python3
"""VON-E-019: stress-test the additive distortion bound at larger widths.

`VON-E-018` found no violations of `d >= |rank x - rank y|` up to closure width 5, but that population contains
only ONE off-diagonal rank pair, so the evidence was thin.  The chain argument does not prove the additive bound:
heights telescope along intact links but a *broken* link can drop the height, so only the multiplicative bound

    r <= (m + 1) * (height + 1)

follows.  This script therefore samples wider closures (6 to 8 vertices) where ranks up to 6 occur, computes d
exactly, and tests both candidates.

Verdict shapes: if the additive bound survives here too, it is worth another proof attempt; if it dies, the
multiplicative bound is the truth and VON-C-000066 must be corrected.
"""
import json, random
from itertools import permutations

random.seed(11)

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
    return vs, edges

def distortion(g1, g2, cap=200000):
    (v1, e1), (v2, e2) = g1, g2
    n = len(v1)
    if n != len(v2):
        return None
    best = None
    perms = list(permutations(range(n)))
    random.shuffle(perms)
    for k, perm in enumerate(perms):
        if k > cap:
            break
        mapped = frozenset((perm[a], perm[b]) for (a, b) in e1)
        d = len(mapped ^ e2)
        if best is None or d < best:
            best = d
            if best == 0:
                break
    return best

def main():
    # bucket sets below rank 7 by closure width, sampling up to N per width
    buckets, N = {}, 4000
    for x in range(400000):
        if rank(x) >= 7:
            continue
        w = len(closure(x))
        if 6 <= w <= 8 and len(buckets.get(w, [])) < N:
            buckets.setdefault(w, []).append(x)

    res = {"widths": sorted(buckets), "additive_violations": 0, "multiplicative_violations": 0,
           "pairs_tested": 0, "worst": None, "examples": []}
    for w, xs in sorted(buckets.items()):
        gs = {x: graph(x) for x in xs}
        for _ in range(600):
            x, y = random.sample(xs, 2)
            d = distortion(gs[x], gs[y])
            if d is None:
                continue
            rk = abs(rank(x) - rank(y))
            res["pairs_tested"] += 1
            if d < rk:
                res["additive_violations"] += 1
                if len(res["examples"]) < 4:
                    res["examples"].append({"x": x, "y": y, "delta": d, "rank_gap": rk,
                                            "width": w, "ranks": [rank(x), rank(y)]})
            # multiplicative: r <= (m+1)(s+1) with r = max rank, s = min rank, m = d
            hi, lo = max(rank(x), rank(y)), min(rank(x), rank(y))
            if hi > (d + 1) * (lo + 1):
                res["multiplicative_violations"] += 1
            if res["worst"] is None or (rk - d) > res["worst"][0]:
                res["worst"] = [rk - d, {"x": x, "y": y, "delta": d, "rank_gap": rk, "width": w}]
    print(json.dumps(res, indent=1))
    return res

if __name__ == "__main__":
    r = main()
    json.dump(r, open("Research/Experiments/von-e-019.json", "w"), indent=1)
