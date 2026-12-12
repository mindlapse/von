#!/usr/bin/env python3
"""VON-E-083 -- does rank = max matching hold at n = 7 and 8?  (stress test of VON-E-082)

VON-E-082 found rank = maximum bipartite matching on 92 sets with n <= 6. Equal rank and term rank is NOT general for 0/1 matrices (the all-ones
matrix has rank 1 and term rank n), so if it holds here it is a property of the membership structure. Larger sizes are where it would break.
"""
import json, random
from itertools import combinations
from fractions import Fraction

random.seed(31)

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
        piv = next((i for i in range(r, n) if M[i][c] != 0), None)
        if piv is None: continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]; M[r] = [v / pv for v in M[r]]
        for i in range(n):
            if i != r and M[i][c] != 0:
                f = M[i][c]; M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
    return r
def max_matching(A, n):
    match = [-1] * n
    def try_(u, seen):
        for v in range(n):
            if A[u][v] and not seen[v]:
                seen[v] = True
                if match[v] == -1 or try_(match[v], seen):
                    match[v] = u; return True
        return False
    return sum(1 for u in range(n) if try_(u, [False] * n))

by_size = {}
for x in all_sets_below_rank(5):
    V = sorted(tc(x), key=rank_)
    by_size.setdefault(len(V), []).append(V)
pool = random.sample(by_size[7], 100) + random.sample(by_size.get(8, [V for V in by_size[7]]), 100)
eq = 0; bad = []
for V in pool:
    n = len(V)
    A = [[1 if V[i] in V[j] else 0 for j in range(n)] for i in range(n)]
    rk, mm = rank_mod(A, n), max_matching(A, n)
    if rk == mm: eq += 1
    else: bad.append({"n": n, "rank": rk, "matching": mm})
print(json.dumps({
    "sets": len(pool), "n": [7, 8],
    "rank_equals_max_matching": eq,
    "mismatches": len(bad), "examples": bad[:3],
    "identity_holds": len(bad) == 0,
}, indent=2))
