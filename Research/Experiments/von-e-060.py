#!/usr/bin/env python3
"""VON-E-060 -- the discriminator is a 4x4 MINOR, not a structural feature.

Theory (VON-C-000172): a nonzero kernel vector has a repeated top weighted level, and singleton levels are weightless. On profile
(1,1,1,2,2) the levels are L0={∅}, L1={x1}, L2={x2,x3}, L3={x4,x5}, L4={root}. Hence every kernel vector is supported on L0 ∪ L2 ∪ L3;
e_∅ is always in the kernel; and a SECOND vector exists iff the restriction of A to rows of rank<=2 and to the 4 columns L2 ∪ L3 is singular.
Test: nullity 3 (192 sets) <=> that 4x4 minor has determinant 0.
"""
import json
from itertools import combinations
from collections import Counter, defaultdict
from fractions import Fraction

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

def rankF2(rows):
    n = len(rows[0]) if rows else 0
    rs = [sum((1 << j) for j, v in enumerate(r) if v % 2) for r in rows]; r = 0
    for c in range(n):
        p = next((i for i in range(r, len(rs)) if (rs[i] >> c) & 1), None)
        if p is None: continue
        rs[r], rs[p] = rs[p], rs[r]
        for i in range(len(rs)):
            if i != r and (rs[i] >> c) & 1: rs[i] ^= rs[r]
        r += 1
    return r

def det(M):
    M = [[Fraction(v) for v in row] for row in M]; n = len(M); d = Fraction(1)
    for c in range(n):
        p = next((i for i in range(c, n) if M[i][c] != 0), None)
        if p is None: return 0
        if p != c: M[c], M[p] = M[p], M[c]; d = -d
        d *= M[c][c]
        for i in range(c + 1, n):
            f = M[i][c] / M[c][c]
            for j in range(c, n): M[i][j] -= f * M[c][j]
    return d

agree = disagree = 0
witness = []
for x in all_sets_below_rank(5):
    V = sorted(tc(x), key=rank)
    prof = tuple(sorted(Counter(rank(v) for v in V).values()))
    if prof != (1, 1, 1, 2, 2): continue
    n = len(V)
    A = [[1 if (V[i] in V[j]) else 0 for j in range(n)] for i in range(n)]
    nul = n - rankF2(A)
    L = defaultdict(list)
    for i, v in enumerate(V): L[rank(v)].append(i)
    rows = [i for i in range(n) if rank(V[i]) <= 2]      # ∅, x1, x2, x3
    cols = L[2] + L[3]                                    # x2,x3,x4,x5
    M = [[A[a][v] for v in cols] for a in rows]
    d = det(M)
    pred = 3 if d == 0 else 2
    if pred == nul: agree += 1
    else:
        disagree += 1
        if len(witness) < 3: witness.append({"nul": nul, "det": str(d), "rows": len(rows), "cols": len(cols)})

print(json.dumps({
    "tested": agree + disagree,
    "minor_singular_iff_nullity_3": disagree == 0,
    "agree": agree, "disagree": disagree, "witnesses": witness,
}, indent=2))
