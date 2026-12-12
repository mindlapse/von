#!/usr/bin/env python3
"""VON-E-086 -- is the rank of the membership matrix the number of distinct rows?

VON-E-085's witness has rank 4 with a matching of 5, and its rows 4 and 5 are identical -- duplicate rows cap the rank where Egervary's matching
bound cannot see them. That suggests the sharp statement: rank = number of distinct rows of A. Cheap to test over every population.
"""
import json, random
from itertools import combinations
from fractions import Fraction

random.seed(5)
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
def rank_mod(A, n):
    M = [[Fraction(v) for v in row] for row in A]; r = 0
    for c in range(n):
        p = next((i for i in range(r, n) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        pv = M[r][c]; M[r] = [v / pv for v in M[r]]
        for i in range(n):
            if i != r and M[i][c] != 0:
                f = M[i][c]; M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
    return r

by_size = {}
for x in all_sets_below_rank(5):
    V = sorted(tc(x), key=rank_)
    by_size.setdefault(len(V), []).append(V)
pool = []
for k, vs in by_size.items():
    pool += vs if len(vs) <= 400 else random.sample(vs, 400)

eq = 0; bad = []
for V in pool:
    n = len(V)
    if n == 0: continue
    A = [[1 if V[i] in V[j] else 0 for j in range(n)] for i in range(n)]
    rk = rank_mod(A, n)
    rows = {tuple(row) for row in A}
    zero_row = tuple([0] * n)
    pred = len(rows) - (1 if zero_row in rows else 0)
    if rk == pred: eq += 1
    else: bad.append({"n": n, "rank": rk, "distinct_rows": len(rows), "pred": pred})
print(json.dumps({
    "sets": len(pool), "rank_equals_distinct_rows_minus_one": eq, "mismatches": len(bad),
    "examples": bad[:4], "identity_holds": len(bad) == 0,
}, indent=2))