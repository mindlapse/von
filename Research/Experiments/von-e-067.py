#!/usr/bin/env python3
"""VON-E-067 -- the mechanism behind nullity <= |L_r| + 1.

Excess = nullity - |L_r| = m - rank(M), where M is the constraint block: rows = vertices of rank < r, columns = vertices of rank <= r,
m = #{rank < r}. So "excess <= 1" is exactly "the rows of M are independent, or carry exactly one relation".

This experiment measures rank(M) against m, and characterises the sets with rank(M) = m - 1: which rows are dependent, and on what.
"""
import json
from itertools import combinations
from collections import Counter, defaultdict

def all_sets_below_rank(n):
    s = [frozenset()]
    for _ in range(n - 1):
        p = list(s); s = [frozenset(c) for k in range(len(p) + 1) for c in combinations(p, k)]
    return s
def tc(x):
    seen, st = {x}, [x]
    while st:
        a = st.pop()
        for y in a:
            if y not in seen: seen.add(y); st.append(y)
    return seen
_c = {}
def rank(x):
    if x in _c: return _c[x]
    r = 0 if not x else 1 + max(rank(y) for y in x); _c[x] = r; return r
def rankQ(rows):
    m = [[__import__("fractions").Fraction(v) for v in r] for r in rows]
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

def nullity(rows, cols, V):
    m = [[1 if V[i] in V[j] else 0 for j in cols] for i in rows]
    nc = len(cols); rk = rankQ(m)
    return nc - rk

dist = Counter(); deficit_by_profile = defaultdict(set); ex = []
for x in all_sets_below_rank(5):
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
    rkM = rankQ(M)
    excess = (len(cols) - rankQ(M)) - len(lev[r])   # nullity(M) - |L_r| = m - rank(M)
    dist[(m, rkM, excess)] += 1
    deficit_by_profile[tuple(sorted(len(L) for L in lev.values()))].add(m - rkM)
    if m - rkM == 1 and len(ex) < 3:
        ex.append({"profile": sorted(len(L) for L in lev.values()), "r": r, "m": m, "rankM": rkM,
                   "row_ranks": sorted(rank(V[i]) for i in rows)})
print(json.dumps({
    "rows_independent_or_one_relation": all((m - rk) <= 1 for (m, rk, _) in dist),
    "m_minus_rank_distribution": {str(k): v for k, v in sorted(Counter(m - rk for (m, rk, _) in dist).items())},
    "excess_equals_m_minus_rank": all(e == m - rk for (m, rk, e) in dist),
    "deficit_determined_by_profile": all(len(v) == 1 for v in deficit_by_profile.values()),
    "examples_deficit_1": ex,
}, indent=2))