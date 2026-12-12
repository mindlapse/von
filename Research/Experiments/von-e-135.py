"""VON-E-135 — c collapses to the edge count of the membership relation.

For u of rank < rank v the pair {u,v} is comparable exactly when u ∈ v (v ∉ u is automatic), so

    c(t) = sum over v in closure of ( #{u : rank u < rank v} - |kids v| )
         = K(profile) - E(t),        K(profile) = sum_r c_r * N_{<r},   E(t) = sum_v |kids v|.

`K` depends only on the level profile, so **inside a fibre c is an affine function of E**, the number of membership edges in the closure.
That converts "the cross-level pair count" into one graph statistic, and makes the interval property a statement about achievable edge counts.

This script checks the identity on every structure of every small fibre.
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


def c_of(t):
    nodes = sorted(closure(t), key=repr)
    return sum(1 for i, u in enumerate(nodes) for v in nodes[i + 1:]
               if rank_of(u) != rank_of(v) and u not in v and v not in u)


def E_of(t): return sum(len(v) for v in closure(t))


def profile(t):
    p = [0] * (rank_of(t) + 1)
    for x in closure(t): p[rank_of(x)] += 1
    return tuple(p)


def K_of(p):
    K, below = 0, 0
    for r, cnt in enumerate(p):
        K += cnt * below
        below += cnt
    return K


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


checked, worst, E_ranges = 0, 0, []
for total in range(2, 8):
    for pc in profiles(total):
        tops = set()
        for res in enumerate_profile(pc):
            for x in res:
                if rank_of(x) == len(pc) - 1 and profile(x) == pc: tops.add(x)
        if not tops: continue
        K = K_of(pc)
        Es = sorted({E_of(t) for t in tops})
        gapE = sorted(set(range(Es[0], Es[-1] + 1)) - set(Es))
        E_ranges.append({"profile": list(pc), "structures": len(tops), "E_lo": Es[0], "E_hi": Es[-1], "E_gaps": gapE})
        for t in tops:
            checked += 1
            worst = max(worst, abs(c_of(t) - (K - E_of(t))))

bad = [e for e in E_ranges if e["E_gaps"]]
out = {"experiment": "VON-E-135",
       "structures_checked": checked, "max_identity_violation": worst,
       "fibres": len(E_ranges), "fibres_with_E_gaps": len(bad), "gap_examples": bad[:3],
       "verdict": "identity holds iff max_identity_violation == 0; interval property <=> no E gaps"}
print(json.dumps(out, indent=2)[:1000])
open("von-e-135.json", "w").write(json.dumps(out, indent=2))
