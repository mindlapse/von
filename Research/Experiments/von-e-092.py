#!/usr/bin/env python3
"""VON-E-092 -- do the row-dependence exceptions come from 2x2 all-ones rectangles?

VON-C-000208: rank = #distinct rows - 1 on 4062/4112 sets, with 50 exceptions from n = 6 up. VON-C-000209 refuted "bipartite cycle" as the cause.
Finer candidate: two distinct rows that are both 1 in the same two columns -- a 2x2 all-ones rectangle. That is the minimal structural pattern making two
support rows agree on more than one coordinate, i.e. the smallest thing a dependency could be built on that distinctness does not already forbid.
"""
import json, random
from itertools import combinations
from fractions import Fraction

random.seed(17)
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
def has_rectangle(A, n):
    """two distinct rows both 1 in the same two distinct columns"""
    for i1, i2 in combinations(range(n), 2):
        common = [j for j in range(n) if A[i1][j] and A[i2][j]]
        if len(common) >= 2: return True
    return False

by_size = {}
for x in all_sets_below_rank(5):
    V = sorted(tc(x), key=rank_)
    by_size.setdefault(len(V), []).append(V)
pool = []
for k, vs in by_size.items():
    pool += vs if len(vs) <= 600 else random.sample(vs, 600)

tab = {True: {True: 0, False: 0}, False: {True: 0, False: 0}}
bad = []
for V in pool:
    n = len(V)
    if n < 2: continue
    A = [[1 if V[i] in V[j] else 0 for j in range(n)] for i in range(n)]
    holds = rank_mod(A, n) == len({tuple(r) for r in A}) - 1
    rect = has_rectangle(A, n)
    tab[holds][rect] += 1
    if not holds and len(bad) < 3:
        bad.append({"n": n, "rank": rank_mod(A, n), "distinct_rows": len({tuple(r) for r in A}), "rectangle": rect})
print(json.dumps({
    "sets": sum(tab[h][r] for h in tab for r in tab[h]),
    "holds_with_rectangle": tab[True][True], "holds_without_rectangle": tab[True][False],
    "fails_with_rectangle": tab[False][True], "fails_without_rectangle": tab[False][False],
    "rectangle_predicts_dependence": tab[False][False] == 0 and tab[True][True] == 0,
    "examples_of_failure": bad,
}, indent=2))
