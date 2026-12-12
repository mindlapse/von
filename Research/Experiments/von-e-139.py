"""VON-E-139 — which fibres DO attain the naive extremes?  A characterisation attempt.

`VON-E-137` found 19/41 fibres with `E_lo = N-1` and 19/41 with `E_hi = N(N-1)/2`.  Both constraints that break the naive formulas are
extensionality (needs two nodes at one rank) and reachability (needs a node that only the root can hold).  The guess: the naive formulas hold
exactly when no level has more than one node, i.e. for the chain profiles.  This script tests that guess against the data.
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


rows = []
for total in range(2, 8):
    for pc in profiles(total):
        tops = set()
        for res in enumerate_profile(pc):
            for x in res:
                if rank_of(x) == len(pc) - 1 and profile(x) == pc: tops.add(x)
        if not tops: continue
        N = sum(pc)
        Es = sorted({E_of(t) for t in tops})
        chain = all(c <= 1 for c in pc)
        rows.append({"profile": list(pc), "N": N, "E_lo": Es[0], "E_hi": Es[-1],
                     "lo_naive": Es[0] == N - 1, "hi_naive": Es[-1] == N * (N - 1) // 2,
                     "all_levels_le_1": chain})

chain_rows = [r for r in rows if r["all_levels_le_1"]]
both = [r for r in rows if r["lo_naive"] and r["hi_naive"]]
out = {"experiment": "VON-E-139", "fibres": len(rows),
       "chain_fibres": len(chain_rows), "chain_all_naive": all(r["lo_naive"] and r["hi_naive"] for r in chain_rows),
       "both_naive": len(both), "both_naive_are_chains": all(r["all_levels_le_1"] for r in both),
       "non_chain_with_lo_naive": [r["profile"] for r in rows if r["lo_naive"] and not r["all_levels_le_1"]][:8],
       "verdict": "if both_naive_are_chains and chain_all_naive, the naive formulas hold exactly for chains"}
print(json.dumps(out, indent=2)[:1200])
open("von-e-139.json", "w").write(json.dumps(out, indent=2))
