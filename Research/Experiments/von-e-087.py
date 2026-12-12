#!/usr/bin/env python3
"""VON-E-087 -- is the row-dependence of the membership matrix exactly the bipartite cycle?

VON-C-000208: rank = #distinct rows - 1 holds on 4062/4112 sets; the 50 failures are genuine dependences among distinct NONZERO rows. Hypothesis:
those happen exactly when the bipartite support graph (row i - column j for i in j) has a cycle. For a forest, rows are like incidence rows and are
independent; a 4-cycle a-b-c-d (i1 in j1, i2 in j1, i2 in j2, i1 in j2) is the classic minimal dependence.
"""
import json, random
from itertools import combinations
from fractions import Fraction

random.seed(13)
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
def has_bipartite_cycle(A, n):
    """Union-find over 2n nodes: row i = i, column j = n + j."""
    parent = list(range(2 * n))
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]; x = parent[x]
        return x
    for i in range(n):
        for j in range(n):
            if A[i][j]:
                a, b = find(i), find(n + j)
                if a == b: return True
                parent[a] = b
    return False

by_size = {}
for x in all_sets_below_rank(5):
    V = sorted(tc(x), key=rank_)
    by_size.setdefault(len(V), []).append(V)
pool = []
for k, vs in by_size.items():
    pool += vs if len(vs) <= 500 else random.sample(vs, 500)

agree = dis = 0; bad = []
for V in pool:
    n = len(V)
    if n < 2: continue
    A = [[1 if V[i] in V[j] else 0 for j in range(n)] for i in range(n)]
    rows = {tuple(row) for row in A}
    pred_eq = rank_mod(A, n) == len(rows) - 1
    forest = not has_bipartite_cycle(A, n)
    if pred_eq == forest: agree += 1
    else:
        dis += 1
        if len(bad) < 4: bad.append({"n": n, "rank_equals_pred": pred_eq, "forest": forest})
print(json.dumps({
    "sets": agree + dis, "agree": agree, "disagree": dis,
    "rank_eq_distinct_minus_1_iff_forest": dis == 0, "disagreements": bad,
}, indent=2))
