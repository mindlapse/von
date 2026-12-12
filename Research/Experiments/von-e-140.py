"""VON-E-140 — closed formulas for the extremes, derived from constraints (A)(B)(C).

Level `r` holds `c_r` nodes; the lower pool has `N_{<r}` nodes of which `c_{r-1}` have rank `r-1`.  A member set must be a nonempty subset of
the pool meeting the rank-(r-1) layer, and distinct nodes at a level need distinct member sets.

* (A) rank      -> every level-`r` node has >= 1 member, and that member has rank exactly `r-1`.
* (C) extensionality -> at most `c_{r-1}` nodes at level `r` can have exactly ONE member (each must pick a different one), so
                        `E_min` at level `r` is `c_r` if `c_r <= c_{r-1}`, else `2 c_r - c_{r-1}`.
* (B) reachability   -> every node of rank `R-1` needs a parent, and only the root can be one, so the root holds at least `c_{R-1}`.

For the MAXIMUM, level `r` nodes can hold any admissible subset: the number of size-`s` choices is `C(N,r) - C(N-c_{r-1},s)`, so the maximum is
the sum of the `c_r` largest feasible sizes.

This script checks both predictions against the measured extremes of all non-empty fibres.
"""
import json
from itertools import combinations
from math import comb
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
    N, total = 0, 0
    for r in range(1, len(pc)):
        below, prev = sum(pc[:r]), pc[r - 1]
        total += max(pc[r], 2 * pc[r] - prev)
        N = below
    # reachability: the root must hold every node of the level below it
    root_forced = pc[-2] if len(pc) >= 2 else 0
    per_level = total - (max(pc[-1], 2 * pc[-1] - pc[-2]) if len(pc) >= 2 else 0)
    return per_level + max(root_forced, 1 if pc[-1] > 0 else 0)


def predict_max(pc):
    total = 0
    for r in range(1, len(pc)):
        below, prev, need = sum(pc[:r]), pc[r - 1], pc[r]
        sizes = []
        for s in range(1, below + 1):
            cnt = comb(below, s) - comb(below - prev, s)
            sizes += [s] * cnt
        have = sorted(sizes, reverse=True)[:need]
        if len(have) < need:
            return None          # infeasible level
        total += sum(have)
    return total


bad_min, bad_max, rows = [], [], 0
for total in range(2, 8):
    for pc in profiles(total):
        tops = set()
        for res in enumerate_profile(pc):
            for x in res:
                if rank_of(x) == len(pc) - 1 and profile(x) == pc: tops.add(x)
        if not tops: continue
        rows += 1
        Es = sorted({E_of(t) for t in tops})
        if predict_min(pc) != Es[0]:
            bad_min.append({"profile": list(pc), "pred": predict_min(pc), "actual": Es[0]})
        pm = predict_max(pc)
        if pm != Es[-1]:
            bad_max.append({"profile": list(pc), "pred": pm, "actual": Es[-1]})

out = {"experiment": "VON-E-140", "fibres": rows,
       "min_formula_failures": len(bad_min), "min_failures": bad_min[:4],
       "max_formula_failures": len(bad_max), "max_failures": bad_max[:4],
       "verdict": "zero failures on both sides makes the extremes closed-form in the profile"}
print(json.dumps(out, indent=2)[:1400])
open("von-e-140.json", "w").write(json.dumps(out, indent=2))
