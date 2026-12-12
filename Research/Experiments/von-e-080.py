#!/usr/bin/env python3
"""VON-E-080 -- does max |det| <= 2 persist at n = 7, and at size 5?

Small-batch by design: wide sweeps time out in this environment, so 30 random seven-vertex sets, all minors of sizes 3, 4 and 5.
If any minor reaches |det| >= 3 the 2-unimodularity law of VON-C-000200 fails.
"""
import json, random
from itertools import combinations
from collections import Counter

random.seed(2026)
def all_sets_below_rank(n):
    s = [frozenset()]
    for _ in range(n - 1):
        p = list(s); s = [frozenset(c) for k in range(len(p) + 1) for c in combinations(p, k)]
    return s
_c = {}
def rank_(x):
    if x in _c: return _c[x]
    r = 0 if not x else 1 + max(rank_(y) for y in x); _c[x] = r; return r
def tc(x):
    seen, st = {x}, [x]
    while st:
        a = st.pop()
        for y in a:
            if y not in seen: seen.add(y); st.append(y)
    return seen
def det(m):
    n = len(m)
    if n == 1: return m[0][0]
    tot = 0
    for j in range(n):
        if m[0][j]:
            sub = [[m[i][k] for k in range(n) if k != j] for i in range(1, n)]
            tot += (-1)**j * m[0][j] * det(sub)
    return tot

sevens = []
for x in all_sets_below_rank(5):
    V = sorted(tc(x), key=rank_)
    if len(V) == 7: sevens.append(V)
sample = random.sample(sevens, 30)
counts = {3: Counter(), 4: Counter(), 5: Counter()}
for V in sample:
    n = len(V)
    A = [[1 if V[i] in V[j] else 0 for j in range(n)] for i in range(n)]
    for k in (3, 4, 5):
        for rs in combinations(range(n), k):
            for cs in combinations(range(n), k):
                counts[k][abs(det([[A[i][j] for j in cs] for i in rs]))] += 1
print(json.dumps({
    "sets_sampled": len(sample), "n": 7,
    "distributions": {str(k): {str(d): c for d, c in sorted(v.items())} for k, v in counts.items()},
    "max_abs_det": {str(k): max(v) for k, v in counts.items()},
    "two_unimodular_on_sample": all(max(v) <= 2 for v in counts.values()),
}, indent=2))
