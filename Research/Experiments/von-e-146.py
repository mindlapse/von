"""VON-E-146 — is the fibre's edge-count distribution always PALINDROMIC?

`VON-E-145` printed binomial coefficients for chains and palindromic coefficients elsewhere.  Palindromicity of `F_p` says the fibre carries an
involution `t -> t*` with `E(t*) = E_min + E_max - E(t)` — a *complement* symmetry, which would explain contiguity without any walk.  This tests
it on every complete fibre with at most 7 nodes, and also reports the chain formula `F = (1+q)^{C(R,2)}`.
"""
import json
from itertools import combinations
from collections import Counter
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


def enumerate_profile(pc, limit=3000000):
    out = []
    def rec(r, assigned, pool):
        if len(out) > limit: return
        if r == len(pc): out.append(list(assigned)); return
        if pc[r] == 0: rec(r + 1, assigned, pool); return
        for ch in combinations(nodes_by_rank(pool, r), pc[r]):
            rec(r + 1, assigned + list(ch), pool | frozenset(ch))
    rec(1, [frozenset()], frozenset([frozenset()]))
    return out, len(out) > limit


def profiles(total):
    o = []
    def rec(parts, left, max_r):
        if left == 0:
            if len(parts) > 1: o.append(tuple(parts))
            return
        if len(parts) > max_r: return
        for x in range(0, left + 1): rec(parts + [x], left - x, max_r)
    for R in range(1, 6): rec([1], total - 1, R + 1)
    return sorted({p for p in o if len(p) <= 6})


rows = []
for total in range(2, 8):
    for pc in profiles(total):
        trees, truncated = enumerate_profile(pc)
        if truncated: continue
        tops = {x for res in trees for x in res if rank_of(x) == len(pc) - 1 and profile(x) == pc}
        if not tops: continue
        dist = Counter(E_of(t) for t in tops)
        lo, hi = min(dist), max(dist)
        coeffs = [dist.get(e, 0) for e in range(lo, hi + 1)]
        chain = all(c <= 1 for c in pc)
        chain_formula = (coeffs == [comb(len(pc) - 2, k) for k in range(len(coeffs))]) if chain else None
        rows.append({"profile": list(pc), "trees": len(tops), "coeffs": coeffs,
                     "palindromic": coeffs == coeffs[::-1], "chain": chain,
                     "chain_binomial_ok": chain_formula})

out = {"experiment": "VON-E-146", "fibres": len(rows),
       "palindromic": sum(r["palindromic"] for r in rows),
       "non_palindromic": [r for r in rows if not r["palindromic"]][:4],
       "chains": sum(r["chain"] for r in rows),
       "chains_matching_binomial": sum(1 for r in rows if r["chain"] and r["chain_binomial_ok"]),
       "verdict": "palindromic in every fibre means the fibre carries a complement involution on E"}
print(json.dumps({k: v for k, v in out.items() if k != "non_palindromic"}, indent=2)[:800])
print("non-palindromic sample:", json.dumps(out["non_palindromic"])[:500])
open("von-e-146.json", "w").write(json.dumps(out, indent=2))
