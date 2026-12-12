#!/usr/bin/env python3
"""VON-E-052 -- orientation check: rows are up-sets, columns are member sets.

`A u v = [u in v]`. Row u is the indicator of {v : u in v} (the up-set of u); column v is the indicator of {u : u in v} (the member
set of v). This counts, over every set below rank 5, how many pairs of vertices share a row and how many share a column.

Expected: rows collide (two distinct vertices can be members of exactly the same sets); columns never collide (extensionality).
This is the experiment that caught the orientation error in VON-C-000162.
"""
import json
from itertools import combinations

def all_sets_below_rank(n):
    s = [frozenset()]
    for _ in range(n - 1):
        p = list(s)
        s = [frozenset(c) for k in range(len(p) + 1) for c in combinations(p, k)]
    return s

def tc(x):
    seen, st = {x}, [x]
    while st:
        a = st.pop()
        for y in a:
            if y not in seen:
                seen.add(y); st.append(y)
    return seen

_c = {}
def rank(x):
    if x in _c: return _c[x]
    r = 0 if not x else 1 + max(rank(y) for y in x)
    _c[x] = r
    return r

sets = all_sets_below_rank(5)
row_coll = col_coll = 0
worst = None
for x in sets:
    A = sorted(tc(x), key=rank)
    n = len(A)
    rows, cols = {}, {}
    for i in range(n):
        r = tuple(1 if A[i] in A[j] else 0 for j in range(n))
        c = tuple(1 if A[j] in A[i] else 0 for j in range(n))
        if r in rows:
            row_coll += 1
            if worst is None:
                worst = {"width": n, "set_rank": rank(x), "pair": [rows[r], i]}
        if c in cols:
            col_coll += 1
        rows[r] = i
        cols[c] = i

print(json.dumps({
    "population": len(sets),
    "row_collisions": row_coll,
    "column_collisions": col_coll,
    "first_row_collision": worst,
    "reading": "rows = up-set indicators (collide); columns = member-set indicators (injective by extensionality)",
    "consequence": "rank(A) = dim span{member-set indicators} by row rank = column rank, and width <= 2^rank counts the COLUMNS",
}, indent=2))
