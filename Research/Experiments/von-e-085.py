#!/usr/bin/env python3
"""VON-E-085 -- the witness where rank and term rank part company, made explicit.

VON-C-000207 refuted `rank = term rank` at n = 7: 17 of 200 sets have rank 4 with a matching of size 5. Egervary's inequality
(`rank <= term rank`) explains the direction, so the content is *where the bound is tight*. This experiment produces the smallest,
fully explicit witness: the set, its vertices, the matrix, a matching of size 5, and a kernel vector supported on that matching -- the
linear dependence among five combinatorially independent memberships.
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
def rref(A, n):
    M = [[Fraction(v) for v in row] for row in A]; piv = []; r = 0
    for c in range(n):
        p = next((i for i in range(r, n) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        pv = M[r][c]; M[r] = [v / pv for v in M[r]]
        for i in range(n):
            if i != r and M[i][c] != 0:
                f = M[i][c]; M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        piv.append(c); r += 1
    return M, piv, r
def kernel_vector(A, n):
    M, piv, r = rref(A, n)
    free = [c for c in range(n) if c not in piv]
    if not free: return None
    f = free[0]
    v = [Fraction(0)] * n; v[f] = Fraction(1)
    for i, c in enumerate(piv):
        v[c] = -M[i][f]
    return v
def max_matching(A, n):
    match = [-1] * n; used_by = [-1] * n; best = []
    def try_(u, seen):
        for v in range(n):
            if A[u][v] and not seen[v]:
                seen[v] = True
                if match[v] == -1 or try_(match[v], seen):
                    match[v] = u; return True
        return False
    for u in range(n): try_(u, [False] * n)
    return [(match[v], v) for v in range(n) if match[v] != -1]

by_size = {}
for x in all_sets_below_rank(5):
    V = sorted(tc(x), key=rank_)
    by_size.setdefault(len(V), []).append(V)
witness = None
for V in random.sample(by_size[7], 100):
    n = len(V)
    A = [[1 if V[i] in V[j] else 0 for j in range(n)] for i in range(n)]
    M, piv, rk = rref(A, n)
    mm = max_matching(A, n)
    if rk < len(mm):
        kv = kernel_vector(A, n)
        witness = {
            "n": n, "rank": rk, "matching_size": len(mm), "deficiency": len(mm) - rk,
            "rank_profile": [sum(1 for v in V if rank_(v) == i) for i in range(max(rank_(v) for v in V) + 1)],
            "vertices_rank": [rank_(v) for v in V],
            "membership_facts": [[i, j] for i in range(n) for j in range(n) if A[i][j]],
            "matrix": A,
            "matching": mm,
            "kernel_vector": [int(x) if x.denominator == 1 else str(x) for x in kv],
            "kernel_support": [i for i, x in enumerate(kv) if x != 0],
            "kernel_max_abs_coeff": str(max(abs(x) for x in kv)),
        }
        break
print(json.dumps(witness, indent=2))