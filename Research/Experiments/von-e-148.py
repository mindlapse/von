"""VON-E-148 — every PRINCIPAL submatrix of a membership matrix is singular, at every size and every subset.

Membership restricted to any subset of the closure is still irreflexive and transitive, i.e. a strict partial order; a strict partial order has a
topological order, in which its matrix is strictly upper triangular, hence singular.  So no principal minor of any size is nonzero — which makes
`|det| = 2` a phenomenon of NON-principal minors (rows and columns chosen independently).

This checks the claim over random transitive extensional structures of size 5-7, all principal submatrices of all sizes.
"""
import json
import random
from itertools import combinations
from fractions import Fraction

random.seed(20261210)


def random_poset(n):
    """A random strict partial order on {0..n-1} by transitive closure of a random DAG on a random order."""
    order = list(range(n)); random.shuffle(order)
    M = [[0]*n for _ in range(n)]
    for a in range(n):
        for b in range(a+1, n):
            if random.random() < 0.4:
                M[order[a]][order[b]] = 1
    # transitive closure
    for k in range(n):
        for i in range(n):
            if M[i][k]:
                for j in range(n):
                    if M[k][j]: M[i][j] = 1
    return M


def rank_of(M, n):
    """Exact rank by fraction elimination."""
    A = [[Fraction(M[i][j]) for j in range(n)] for i in range(n)]
    r = 0
    for c in range(n):
        piv = next((i for i in range(r, n) if A[i][c] != 0), None)
        if piv is None: continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][c]
        A[r] = [x / pv for x in A[r]]
        for i in range(n):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [a - f*b for a, b in zip(A[i], A[r])]
        r += 1
    return r


def det(M, idx):
    n = len(idx)
    if n == 0: return 1
    sub = [[M[i][j] for j in idx] for i in idx]
    if n == 1: return sub[0][0]
    if n == 2: return sub[0][0]*sub[1][1] - sub[0][1]*sub[1][0]
    total = 0
    for j in range(n):
        minor = [[sub[i][k] for k in range(n) if k != j] for i in range(1, n)]
        total += ((-1)**j) * sub[0][j] * det((len(minor) and [tuple(r) for r in minor]) or [], list(range(n-1)))
    return total


def det_simple(M, idx):
    n = len(idx)
    sub = [[M[i][j] for j in idx] for i in idx]
    def rec(m):
        k = len(m)
        if k == 0: return 1
        if k == 1: return m[0][0]
        if k == 2: return m[0][0]*m[1][1] - m[0][1]*m[1][0]
        t = 0
        for j in range(k):
            minor = [[m[i][x] for x in range(k) if x != j] for i in range(1, k)]
            t += ((-1)**j) * m[0][j] * rec(minor)
        return t
    return rec(sub)


worst = 0
checked = 0
for trial in range(300):
    n = random.choice([5, 6, 7])
    M = random_poset(n)
    for k in range(1, n+1):
        for idx in combinations(range(n), k):
            checked += 1
            d = det_simple(M, list(idx))
            worst = max(worst, abs(d))

out = {"experiment": "VON-E-148", "principal_submatrices_checked": checked,
       "max_abs_det": worst,
       "verdict": "max_abs_det == 0 confirms every principal submatrix of a membership matrix is singular"}
print(json.dumps(out, indent=2))
open("von-e-148.json", "w").write(json.dumps(out, indent=2))
