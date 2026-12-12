#!/usr/bin/env python3
"""VON-E-069 -- what does the excess count?

VON-C-000187: excess = m - rank(A[rank < r, rank <= r]) is unbounded (up to 12 at rank 8) and appears to grow with the number of repeated
levels. Candidates tested on the same randomized rank 6-8 population plus the complete rank <= 4 enumeration:

  C1  excess = number of levels <= r with size >= 2
  C2  excess = sum over those levels of (size - 1)
  C3  excess = number of levels < r with size >= 2
  C4  excess = (number of levels <= r with size >= 2) - 1
"""
import json, random
from collections import Counter, defaultdict
from fractions import Fraction

random.seed(4242)
def random_set(level_sets, k):
    if not level_sets[-1] or random.random() < 0.25: return frozenset()
    base = random.sample(level_sets[-1], min(len(level_sets[-1]), random.randint(1, 3)))
    extra = set()
    for _ in range(random.randint(0, 4)):
        lv = random.randint(0, len(level_sets) - 1)
        if level_sets[lv]: extra.add(random.choice(level_sets[lv]))
    return frozenset(set(base) | extra)
def build_rank_levels(K):
    levels = {0: [frozenset()]}
    for k in range(1, K + 1):
        pool = []
        for _ in range(min(300, 2 * len(levels) + 4)):
            pool.append(random_set([levels[i] for i in range(k)], k))
        levels[k] = sorted(set(pool), key=id)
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

def analyse(x):
    V = sorted(tc(x), key=rank); n = len(V)
    lev = defaultdict(list)
    for i, v in enumerate(V): lev[rank(v)].append(i)
    rep = sorted(r for r, L in lev.items() if len(L) >= 2)
    if not rep: return None
    r = rep[-1]
    rows = [i for i in range(n) if rank(V[i]) < r]
    cols = [i for i in range(n) if rank(V[i]) <= r]
    d = len(rows) - rankQ([[1 if V[a] in V[v] else 0 for v in cols] for a in rows])
    nrep_le = sum(1 for i, L in lev.items() if i <= r and len(L) >= 2)
    nrep_lt = sum(1 for i, L in lev.items() if i < r and len(L) >= 2)
    sum_minus1 = sum(len(L) - 1 for i, L in lev.items() if i <= r and len(L) >= 2)
    return d, nrep_le, nrep_lt, sum_minus1

samples = []
for K in (6, 7, 8):
    levels = build_rank_levels(K)
    for x in levels[K][:250]:
        a = analyse(x)
        if a: samples.append(a)
res = {"samples": len(samples)}
for name, idx in (("C1_nrep_le", 1), ("C3_nrep_lt", 2), ("C2_sum_minus1", 3)):
    ok = sum(1 for s in samples if s[0] == s[idx])
    res[name] = {"agree": ok, "of": len(samples)}
res["C4_nrep_le_minus1"] = {"agree": sum(1 for s in samples if s[0] == max(0, s[1] - 1)), "of": len(samples)}
res["deficit_distribution"] = {str(k): v for k, v in sorted(Counter(s[0] for s in samples).items())}
res["nrep_le_distribution"] = {str(k): v for k, v in sorted(Counter(s[1] for s in samples).items())}
print(json.dumps(res, indent=2))
