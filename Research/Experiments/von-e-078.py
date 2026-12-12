#!/usr/bin/env python3
"""VON-E-078 -- exhibit the det-2 non-principal 3x3 minor explicitly (refutes total unimodularity)."""
import json
from itertools import combinations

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
def det3(a, b, c):
    return a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0]) + a[2]*(b[0]*c[1]-b[1]*c[0])

found = []
for x in all_sets_below_rank(5):
    V = sorted(tc(x), key=rank_)
    n = len(V)
    if n > 5: continue
    A = [[1 if V[i] in V[j] else 0 for j in range(n)] for i in range(n)]
    for rs in combinations(range(n), 3):
        for cs in combinations(range(n), 3):
            M = [[A[i][j] for j in cs] for i in rs]
            d = det3(M[0], M[1], M[2])
            if abs(d) == 2 and len(found) < 4:
                found.append({
                    "det": d, "rows": list(rs), "cols": list(cs),
                    "minor": M,
                    "row_vertices_rank": [rank_(V[i]) for i in rs],
                    "col_vertices_rank": [rank_(V[j]) for j in cs],
                    "membership_facts": [f"{rs[k]}({rank_(V[rs[k]])}) in {cs[l]}({rank_(V[cs[l]])})"
                                         for k in range(3) for l in range(3) if M[k][l]],
                    "set": sorted(map(str, [sorted(map(str, v)) for v in V])),
                })
print(json.dumps({"det2_nonprincipal_minors_found": len(found), "examples": found}, indent=2))
