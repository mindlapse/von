#!/usr/bin/env python3
"""VON-E-077 -- non-principal 3x3 and 4x4 minors, EXHAUSTIVE but only for sets with <= 5 vertices.

Scope cut after three timeouts on larger sweeps: this environment cannot run nested-loop determinant sweeps over the n=7 population inside the
tool timeout. Sets with at most 5 vertices number 80, so the sweep is 80 x C(5,3)^2 = 8,000 determinants and finishes instantly.

Rows and columns are chosen INDEPENDENTLY (non-principal), which is the case VON-C-000198 left open.
"""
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
def det4(m):
    def d3(x):
        return x[0][0]*(x[1][1]*x[2][2]-x[1][2]*x[2][1]) - x[0][1]*(x[1][0]*x[2][2]-x[1][2]*x[2][0]) + x[0][2]*(x[1][0]*x[2][1]-x[1][1]*x[2][0])
    return sum((-1)**j * m[0][j] * d3([[m[i][k] for k in range(4) if k != j] for i in (1, 2, 3)]) for j in range(4))

sets = []
for x in all_sets_below_rank(5):
    V = sorted(tc(x), key=rank_)
    if len(V) <= 5: sets.append(V)

m3 = m4 = 0; w3 = w4 = None; n3 = n4 = 0
for V in sets:
    n = len(V)
    A = [[1 if V[i] in V[j] else 0 for j in range(n)] for i in range(n)]
    for rs in combinations(range(n), 3):
        for cs in combinations(range(n), 3):
            d = abs(det3([A[rs[0]][j] for j in cs], [A[rs[1]][j] for j in cs], [A[rs[2]][j] for j in cs]))
            n3 += 1
            if d > m3: m3 = d; w3 = {"n": n, "rows": list(rs), "cols": list(cs), "det": d}
    for rs in combinations(range(n), 4):
        for cs in combinations(range(n), 4):
            d = abs(det4([[A[i][j] for j in cs] for i in rs]))
            n4 += 1
            if d > m4: m4 = d; w4 = {"n": n, "rows": list(rs), "cols": list(cs), "det": d}
print(json.dumps({"sets": len(sets), "minors_3x3": n3, "max_abs_det_3x3": m3, "witness_3x3": w3,
                  "minors_4x4": n4, "max_abs_det_4x4": m4, "witness_4x4": w4,
                  "all_nonprincipal_unimodular_up_to_4_for_n_le_5": max(m3, m4) <= 1}, indent=2))
