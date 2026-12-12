"""VON-E-137 — are the EXTREMES of E in a fibre given by closed formulas?

Now that `c = K(profile) - E` is a theorem (`Von.card_crossPairs_add_edges`), the range of `c` on a fibre is the range of `E` reflected.  Two
candidate extremes, with `N = sum_r c_r` the closure size:

    E_lo =?= N - 1          (every node of positive rank has exactly one member: the tree of an ordinal)
    E_hi =?= N (N - 1) / 2  (every possible membership realised: the transitive, totally-comparable tree)

`E_hi` is also the trivial ceiling, since membership raises rank.  `E_lo` is *not* always attainable: extensionality forbids two nodes of the
same rank from sharing a single member, so it can only hold where the level counts allow it.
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


rows, lo_ok, hi_ok, lo_strict, hi_strict = [], 0, 0, 0, 0
for total in range(2, 8):
    for pc in profiles(total):
        tops = set()
        for res in enumerate_profile(pc):
            for x in res:
                if rank_of(x) == len(pc) - 1 and profile(x) == pc: tops.add(x)
        if not tops: continue
        N = sum(pc)
        Es = sorted({E_of(t) for t in tops})
        lo, hi = Es[0], Es[-1]
        cand_lo, cand_hi = N - 1, N * (N - 1) // 2
        rows.append({"profile": list(pc), "N": N, "E_lo": lo, "E_hi": hi,
                     "N_minus_1": cand_lo, "choose2": cand_hi,
                     "lo_matches": lo == cand_lo, "hi_matches": hi == cand_hi})
        lo_ok += lo == cand_lo; hi_ok += hi == cand_hi
        lo_strict += lo > cand_lo; hi_strict += hi < cand_hi

out = {"experiment": "VON-E-137", "fibres": len(rows),
       "E_lo_equals_N_minus_1": lo_ok, "E_lo_strictly_above": lo_strict,
       "E_hi_equals_choose2": hi_ok, "E_hi_strictly_below": hi_strict,
       "lo_failures": [r for r in rows if not r["lo_matches"]][:4],
       "hi_failures": [r for r in rows if not r["hi_matches"]][:4],
       "verdict": "closed formulas hold iff the counters equal the fibre count"}
print(json.dumps(out, indent=2)[:1500])
open("von-e-137.json", "w").write(json.dumps(out, indent=2))
