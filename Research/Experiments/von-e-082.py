#!/usr/bin/env python3
"""VON-E-082 -- is the rank of the membership matrix the size of a maximum matching?

VON-C-000206 proved the membership matrix has permanent 0 and no perfect matching, i.e. a combinatorial obstruction. The natural quantitative
successor: the **term rank** (maximum number of memberships no two sharing a vertex) is the largest matching in the bipartite graph of `in`. For
0/1 matrices rank <= term rank always; the question is whether equality holds here, which would give a purely combinatorial characterisation of
the linear rank -- a genuine set/graph/linear-algebra identity.

Populations: all sets with <= 4 vertices exhaustively, plus a sample of 5- and 6-vertex sets.
"""
import json, random
from itertools import combinations
from fractions import Fraction

random.seed(7)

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
    """Exact rank over Q by fraction elimination."""
    M = [[Fraction(v) for v in row] for row in A]
    r = 0
    for c in range(n):
        piv = next((i for i in range(r, n) if M[i][c] != 0), None)
        if piv is None: continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        M[r] = [v / pv for v in M[r]]
        for i in range(n):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
    return r

def max_matching(A, n):
    """Bipartite matching: left i -> right j when A[i][j] != 0. Kuhn's algorithm."""
    match = [-1] * n
    def try_(u, seen):
        for v in range(n):
            if A[u][v] and not seen[v]:
                seen[v] = True
                if match[v] == -1 or try_(match[v], seen):
                    match[v] = u
                    return True
        return False
    return sum(1 for u in range(n) if try_(u, [False] * n))

pool = []
for x in all_sets_below_rank(5):
    V = sorted(tc(x), key=rank_)
    if len(V) <= 4: pool.append(V)
big = []
for x in all_sets_below_rank(5):
    V = sorted(tc(x), key=rank_)
    if len(V) in (5, 6): big.append(V)
pool += random.sample(big, 80)

eq = 0; rank_lt = []; rank_gt = []
for V in pool:
    n = len(V)
    A = [[1 if V[i] in V[j] else 0 for j in range(n)] for i in range(n)]
    rk, mm = rank_mod(A, n), max_matching(A, n)
    if rk == mm: eq += 1
    elif rk < mm: rank_lt.append({"n": n, "rank": rk, "matching": mm})
    else: rank_gt.append({"n": n, "rank": rk, "matching": mm})

print(json.dumps({
    "sets": len(pool),
    "rank_equals_max_matching": eq,
    "rank_less_than_matching": len(rank_lt),
    "rank_greater_than_matching": len(rank_gt),
    "examples_rank_lt": rank_lt[:3],
    "examples_rank_gt": rank_gt[:3],
    "identity_holds": len(rank_lt) == 0 and len(rank_gt) == 0,
}, indent=2))
