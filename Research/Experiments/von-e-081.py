#!/usr/bin/env python3
"""VON-E-081 -- are principal minors of size >= 2 identically zero?  (scope cut: <= 4 vertices exhaustive + 60 random larger sets)

A principal minor of a matrix with vanishing diagonal and acyclic support has determinant EXACTLY zero: a non-identity permutation contributes a
nonzero product only if it is supported entirely on memberships, i.e. contains a support cycle, which well-foundedness of `in` forbids; and the
identity contributes the product of the diagonal, which is 0.
"""
import json, random
from itertools import combinations
from collections import Counter

random.seed(11)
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

pool = []
for x in all_sets_below_rank(5):
    V = sorted(tc(x), key=rank_)
    if len(V) <= 4: pool.append(("exh", V))
for x in all_sets_below_rank(5):
    V = sorted(tc(x), key=rank_)
    if len(V) in (5, 6): pool.append(("samp", V))
extra = [p for p in pool if p[0] == "samp"]
pool = [p for p in pool if p[0] == "exh"] + random.sample(extra, 60)

princ = Counter(); nonzero = 0; tested_sets = 0
for _, V in pool:
    tested_sets += 1
    n = len(V)
    if n < 2: continue
    A = [[1 if V[i] in V[j] else 0 for j in range(n)] for i in range(n)]
    for k in range(2, n + 1):
        for ss in combinations(range(n), k):
            princ[k] += 1
            if det([[A[i][j] for j in ss] for i in ss]) != 0: nonzero += 1
print(json.dumps({
    "sets_tested": tested_sets,
    "principal_minors_by_size": {str(k): v for k, v in sorted(princ.items())},
    "total_principal_minors": sum(princ.values()),
    "nonzero_det_count": nonzero,
    "all_principal_minors_size_ge_2_are_zero": nonzero == 0,
}, indent=2))
