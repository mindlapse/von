#!/usr/bin/env python3
"""VON-E-075 -- is the rank of the membership matrix field-independent?  (new direction)

The rank front computed ranks over GF(2) in the early experiments (for speed) and over Q in the later ones, and never asked whether the two agree.
For a 0/1 incidence matrix they need not: the rank over a field of characteristic p can DROP when a dependence has p-torsion (e.g. the three
columns summing to zero over GF(2) but not over Q).

Measured for every set below rank 5: rank over Q, over GF(2), over GF(3), over GF(5). Reports any disagreement, with the smallest witness.
"""
import json
from itertools import combinations
from collections import Counter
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
def rank_(x):
    if x in _c: return _c[x]
    r = 0 if not x else 1 + max(rank_(y) for y in x); _c[x] = r; return r

def rk_Q(M):
    m = [[Fraction(v) for v in r] for r in M]
    nc = len(m[0]) if m else 0; rk = 0
    for c in range(nc):
        p = next((i for i in range(rk, len(m)) if m[i][c] != 0), None)
        if p is None: continue
        m[rk], m[p] = m[p], m[rk]
        pv = m[rk][c]; m[rk] = [v / pv for v in m[rk]]
        for i in range(len(m)):
            if i != rk and m[i][c] != 0:
                f = m[i][c]; m[i] = [a - f * b for a, b in zip(m[i], m[rk])]
        rk += 1
    return rk
def rk_p(M, p):
    m = [[v % p for v in r] for r in M]
    nc = len(m[0]) if m else 0; rk = 0
    for c in range(nc):
        piv = next((i for i in range(rk, len(m)) if m[i][c] % p != 0), None)
        if piv is None: continue
        m[rk], m[piv] = m[piv], m[rk]
        inv = pow(m[rk][c], p - 2, p)
        m[rk] = [(v * inv) % p for v in m[rk]]
        for i in range(len(m)):
            if i != rk and m[i][c] % p != 0:
                f = m[i][c]; m[i] = [(a - f * b) % p for a, b in zip(m[i], m[rk])]
        rk += 1
    return rk

diff = Counter(); witnesses = []
for x in all_sets_below_rank(5):
    V = sorted(tc(x), key=rank_); n = len(V)
    M = [[1 if V[i] in V[j] else 0 for j in range(n)] for i in range(n)]
    q = rk_Q(M); r2 = rk_p(M, 2); r3 = rk_p(M, 3); r5 = rk_p(M, 5)
    key = (q, r2, r3, r5)
    diff[key] += 1
    if len(set(key)) > 1 and len(witnesses) < 5:
        witnesses.append({"n": n, "rankQ": q, "rankGF2": r2, "rankGF3": r3, "rankGF5": r5,
                          "profile": [rank_(v) for v in V]})
print(json.dumps({
    "field_independent": all(len(set(k)) == 1 for k in diff),
    "distribution_(Q,GF2,GF3,GF5)": {str(k): v for k, v in sorted(diff.items())},
    "witnesses": witnesses,
}, indent=2))
