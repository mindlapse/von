#!/usr/bin/env python3
"""VON-E-079 -- the size distribution of minors: how much torsion does the membership matrix carry?

VON-C-000199: det-2 non-principal 3x3 minors exist, so the kernel lattice is not saturated -- which is why integral kernel vectors reach
coefficient 3 (VON-C-000165). Natural quantitative question: what is the largest |det| attained by a k x k minor, and does it grow with k?

Measured exhaustively over all sets with at most 6 vertices (304 sets): every 3x3 and every 4x4 minor, rows and columns chosen independently.
"""
import json
from itertools import combinations
from collections import Counter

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
    if len(V) <= 6: sets.append(V)

d3 = Counter(); d4 = Counter()
for V in sets:
    n = len(V)
    A = [[1 if V[i] in V[j] else 0 for j in range(n)] for i in range(n)]
    for rs in combinations(range(n), 3):
        for cs in combinations(range(n), 3):
            d3[abs(det3([A[rs[0]][j] for j in cs], [A[rs[1]][j] for j in cs], [A[rs[2]][j] for j in cs]))] += 1
    for rs in combinations(range(n), 4):
        for cs in combinations(range(n), 4):
            d4[abs(det4([[A[i][j] for j in cs] for i in rs]))] += 1
print(json.dumps({
    "sets": len(sets),
    "3x3_abs_det_distribution": {str(k): v for k, v in sorted(d3.items())},
    "4x4_abs_det_distribution": {str(k): v for k, v in sorted(d4.items())},
    "max_3x3": max(d3), "max_4x4": max(d4),
}, indent=2))
