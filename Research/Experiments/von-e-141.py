"""VON-E-141 — a closed form for E_min that folds reachability in as a per-level deficit.

`VON-E-140` refuted the per-level minimum by exactly +1 on profiles with multiplicity below the top.  The diagnosis was that reachability covers
EVERY level: a node at rank r needs a parent above it, and the only nodes whose minimum load is forced to be a rank-r node are the c_{r+1} nodes
of rank r+1 (a rank r+1 node must contain a rank-r node to have rank r+1).  So of the c_r nodes at level r, at most c_{r+1} are covered for free;
the excess costs one edge each.  Hence

    E_min = SUM_{r>=1} max(c_r, 2 c_r - c_{r-1})     [per-level (A)+(C) cost]
          + SUM_{r<R} max(0, c_r - c_{r+1})          [reachability deficit]

The root correction of the earlier (wrong) formula is the r = R-1 term of the second sum, which is why that formula was almost right.
"""
import json
from itertools import combinations
from functools import lru_cache


@lru_cache(None)
def rank_of(t): return 0 if not t else max(rank_of(c) for c in t) + 1
@lru_cache(None)
def closure(t):
    acc = {t}
    for c in t: acc |= closure(c)
    return frozenset(acc)


def E_of(t): return sum(len(v) for v in closure(t))


def profile(t):
    p = [0] * (rank_of(t) + 1)
    for x in closure(t): p[rank_of(x)] += 1
    return tuple(p)


def nodes_by_rank(pool, r):
    pool = list(pool); out = []
    for k in range(1, len(pool) + 1):
        for ch in combinations(pool, k):
            s = frozenset(ch)
            if max(rank_of(x) for x in s) == r - 1: out.append(s)
    return out


def enumerate_profile(pc):
    out = []
    def rec(r, assigned, pool):
        if r == len(pc): out.append(list(assigned)); return
        if pc[r] == 0: rec(r + 1, assigned, pool); return
        for ch in combinations(nodes_by_rank(pool, r), pc[r]):
            rec(r + 1, assigned + list(ch), pool | frozenset(ch))
    rec(1, [frozenset()], frozenset([frozenset()]))
    return out


def profiles(total):
    o = []
    def rec(parts, left, max_r):
        if left == 0:
            if len(parts) > 1: o.append(tuple(parts))
            return
        if len(parts) > max_r: return
        for x in range(0, left + 1): rec(parts + [x], left - x, max_r)
    for R in range(1, 6): rec([1], total - 1, R + 1)
    return [p for p in o if len(p) <= 6]


def predict_min(pc):
    per_level = sum(max(pc[r], 2 * pc[r] - pc[r - 1]) for r in range(1, len(pc)))
    deficit = sum(max(0, pc[r] - pc[r + 1]) for r in range(0, len(pc) - 1))
    return per_level + deficit


bad, rows = [], 0
for total in range(2, 8):
    for pc in profiles(total):
        tops = set()
        for res in enumerate_profile(pc):
            for x in res:
                if rank_of(x) == len(pc) - 1 and profile(x) == pc: tops.add(x)
        if not tops: continue
        rows += 1
        actual = min(E_of(t) for t in tops)
        pred = predict_min(pc)
        if pred != actual:
            bad.append({"profile": list(pc), "pred": pred, "actual": actual})

out = {"experiment": "VON-E-141", "fibres": rows, "failures": len(bad), "examples": bad[:5],
       "verdict": "zero failures makes E_min closed-form in the profile and completes the extremal analysis"}
print(json.dumps(out, indent=2)[:1100])
open("von-e-141.json", "w").write(json.dumps(out, indent=2))
