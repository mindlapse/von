#!/usr/bin/env python3
"""VON-E-068 -- does `m - rank(M) <= 1` survive above rank 5?  (randomized)

`VON-C-000186` measured `m - rank(M) in {0,1}` over ALL 65,536 sets below rank 5. That population cannot be enumerated further (there are
2^65536 sets of rank 5), so this is a randomized test: build random hereditarily finite sets of rank up to N and check the same quantity.

If it can be 2, then `nullity <= |L_r| + 1` is false in general and only holds in the enumerated range -- which would be a correction of the
stated law, not a detail.
"""
import json, random
from collections import Counter, defaultdict
from fractions import Fraction

random.seed(20261210)

_kid_cache = {}
def kid(x):
    """Canonical structural key as a nested tuple: deterministic, unlike `id`."""
    if x in _kid_cache: return _kid_cache[x]
    t = tuple(sorted(kid(y) for y in x))
    _kid_cache[x] = t; return t

def random_set(level_sets, k):
    """A random set of rank <= k: any union of level sets, plus one set of the previous rank to force rank k."""
    if not level_sets[-1] or random.random() < 0.25:
        return frozenset()
    base = random.sample(level_sets[-1], min(len(level_sets[-1]), random.randint(1, 3)))
    extra = set()
    for _ in range(random.randint(0, 4)):
        lv = random.randint(0, len(level_sets) - 1)
        if level_sets[lv]:
            extra.add(random.choice(level_sets[lv]))
    return frozenset(set(base) | extra)

def build_rank_levels(K):
    levels = {0: [frozenset()]}
    for k in range(1, K + 1):
        pool = sorted({s for lv in levels.values() for s in lv}, key=kid)
        new = set()
        for _ in range(min(400, 2 * len(pool) + 4)):
            cand = random_set([levels[i] for i in range(k)], k)
            new.add(cand)
        levels[k] = sorted(new, key=kid)
    return levels

_c = {}
def rank(x):
    if x in _c: return _c[x]
    r = 0 if not x else 1 + max(rank(y) for y in x); _c[x] = r; return r
def tc(x):
    seen, st = {x}, [x]
    while st:
        a = st.pop()
        for y in a:
            if y not in seen: seen.add(y); st.append(y)
    return seen
def rankQ(rows):
    m = [[Fraction(v) for v in r] for r in rows]
    nc = len(m[0]) if m else 0; rk = 0
    for c in range(nc):
        p = next((i for i in range(rk, len(m)) if m[i][c] != 0), None)
        if p is None: continue
        m[rk], m[p] = m[p], m[rk]
        pv = m[rk][c]; m[rk] = [v / pv for v in m[rk]]
        for i in range(len(m)):
            if i != rk and m[i][c] != 0:
                f = m[i][c]; m[i] = [a - f * b for a, b in zip(m[i], m[rk])]
        rk += 1
    return rk

dist = Counter(); by_rank = defaultdict(Counter); worst = []
for K in (6, 7, 8):
    levels = build_rank_levels(K)
    for x in levels[K][:400]:
        V = sorted(tc(x), key=rank); n = len(V)
        lev = defaultdict(list)
        for i, v in enumerate(V): lev[rank(v)].append(i)
        rep = sorted(r for r, L in lev.items() if len(L) >= 2)
        if not rep: continue
        r = rep[-1]
        rows = [i for i in range(n) if rank(V[i]) < r]
        cols = [i for i in range(n) if rank(V[i]) <= r]
        m = len(rows)
        M = [[1 if V[a] in V[v] else 0 for v in cols] for a in rows]
        d = m - rankQ(M)
        dist[d] += 1
        by_rank[K][d] += 1
        if d > 1 and len(worst) < 3:
            worst.append({"K": K, "n": n, "r": r, "m": m, "deficit": d,
                          "profile": sorted(len(L) for L in lev.values())})
print(json.dumps({
    "samples": sum(dist.values()),
    "m_minus_rank_distribution": {str(k): v for k, v in sorted(dist.items())},
    "by_max_rank": {str(k): {str(a): b for a, b in sorted(v.items())} for k, v in by_rank.items()},
    "law_holds_above_rank_5": max(dist) <= 1,
    "counterexamples": worst,
}, indent=2))