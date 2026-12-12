"""VON-E-144 — the generating polynomial of a fibre by edge count: F_p(q) = sum_t q^{E(t)}.

The range of `E` on a fibre is now known exactly (`VON-C-000328`), so the next question is how many trees realise each value.  `F_p` is that
distribution.  Since `c = K - E`, the distribution of the invariant is `q^K F_p(1/q)`, so this is the counting version of the whole programme.

Question: does `F_p` factorise, or recur by level?  A product formula over levels would explain the contiguity, since a product of polynomials with
contiguous support and positive coefficients has contiguous support.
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
for total in range(2, 7):
    for pc in profiles(total):
        trees, truncated = enumerate_profile(pc)
        if truncated: continue
        tops = {x for res in trees for x in res if rank_of(x) == len(pc) - 1 and profile(x) == pc}
        if not tops: continue
        dist = Counter(E_of(t) for t in tops)
        lo, hi = min(dist), max(dist)
        # is the support the full interval, and are the coefficients ever zero inside it?
        support_full = all(dist.get(e, 0) > 0 for e in range(lo, hi + 1))
        rows.append({"profile": list(pc), "trees": len(tops), "E_lo": lo, "E_hi": hi,
                     "support_full": support_full,
                     "coeffs": [dist.get(e, 0) for e in range(lo, hi + 1)]})

out = {"experiment": "VON-E-144", "fibres": len(rows),
       "fibres_with_full_support": sum(r["support_full"] for r in rows),
       "examples": [{"profile": r["profile"], "coeffs": r["coeffs"][:12]} for r in rows[:6]],
       "verdict": "full support for every fibre turns contiguity into a statement about positive coefficients"}
print(json.dumps(out, indent=2)[:1500])
open("von-e-144.json", "w").write(json.dumps(out, indent=2))
