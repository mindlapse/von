"""VON-E-145 — print the fibre polynomials for distinct profiles, and test two structural guesses.

F_p(q) = sum over the fibre of q^{E(t)}.  Since support is full in every fibre measured (`VON-E-144`), contiguity is exactly "all coefficients
positive".  Two guesses this script tests:

  G1  F factors as a product over levels of level-local polynomials;
  G2  the coefficients are the q-binomial-type numbers counting distinct-size member-set choices.

Printing the polynomials is the point: a product formula should be visible at these sizes.
"""
import json
from itertools import combinations
from collections import Counter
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


def enumerate_profile(pc, limit=2000000):
    out = []
    def rec(r, assigned, pool):
        if len(out) > limit: return
        if r == len(pc): out.append(list(assigned)); return
        if pc[r] == 0: rec(r + 1, assigned, pool); return
        for ch in combinations(nodes_by_rank(pool, r), pc[r]):
            rec(r + 1, assigned + list(ch), pool | frozenset(ch))
    rec(1, [frozenset()], frozenset([frozenset()]))
    return out, len(out) > limit


rows = []
for pc in [(1, 1), (1, 1, 1), (1, 2), (1, 1, 2), (1, 2, 1), (1, 1, 1, 1), (1, 1, 2, 1),
           (1, 1, 1, 2), (1, 1, 1, 1, 1), (1, 1, 1, 2, 1)]:
    trees, truncated = enumerate_profile(pc)
    if truncated:
        rows.append({"profile": list(pc), "truncated": True}); continue
    tops = {x for res in trees for x in res if rank_of(x) == len(pc) - 1 and profile(x) == pc}
    if not tops:
        rows.append({"profile": list(pc), "trees": 0, "note": "empty fibre"}); continue
    dist = Counter(E_of(t) for t in tops)
    lo, hi = min(dist), max(dist)
    rows.append({"profile": list(pc), "trees": len(tops), "E_lo": lo, "E_hi": hi,
                 "coeffs": [dist.get(e, 0) for e in range(lo, hi + 1)]})

for r in rows:
    print(r["profile"], "trees", r.get("trees"), "E", r.get("E_lo"), "..", r.get("E_hi"), "coeffs", r.get("coeffs"))
open("von-e-145.json", "w").write(json.dumps(rows, indent=2))
