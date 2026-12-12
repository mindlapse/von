#!/usr/bin/env python3
"""VON-E-051 -- is "an r-dimensional subspace of Q^n contains at most 2^r zero-one vectors" TRUE?

`VON-C-000159` conjectured `width <= 2^rank(A)` for the membership matrix, because its rows are distinct 0/1 vectors in the
r-dimensional row space. That reduction is only as good as the general lemma, so test the lemma directly, on subspaces that have
nothing to do with hereditarily finite sets:

  * random r-dimensional subspaces of Q^n spanned by random small-integer vectors,
  * random 0/1 subspaces (spanned by random 0/1 vectors), which are the extremal candidates,
  * and the known-extremal family (coordinate-equality subspaces, which attain 2^r).

Count the 0/1 vectors in each span by exact rational elimination over all 2^n candidate vectors (n small) or by solving in the
basis (n up to 12).
"""
import json, random, itertools
from fractions import Fraction

rng = random.Random(20261211)

def normalise(M, ncols):
    """Row-reduce a list of rows over Q; return reduced basis."""
    m = [[Fraction(v) for v in r] for r in M]
    rows = len(m)
    piv = []
    r = 0
    for c in range(ncols):
        p = next((i for i in range(r, rows) if m[i][c] != 0), None)
        if p is None: continue
        m[r], m[p] = m[p], m[r]
        pv = m[r][c]
        m[r] = [x / pv for x in m[r]]
        for i in range(rows):
            if i != r and m[i][c] != 0:
                f = m[i][c]
                m[i] = [a - f * b for a, b in zip(m[i], m[r])]
        piv.append(c)
        r += 1
        if r == rows: break
    return m[:r], piv

def in_span(basis, piv, v):
    """Is v (tuple of ints) in the span of the reduced basis?"""
    if not basis:
        return all(x == 0 for x in v)
    # solve: for each pivot column, coefficient is determined
    coeffs = [Fraction(0)] * len(basis)
    for i, c in enumerate(piv):
        coeffs[i] = Fraction(v[c])
    # check consistency
    for j in range(len(v)):
        s = sum(coeffs[i] * basis[i][j] for i in range(len(basis)))
        if s != v[j]:
            return False
    return True

def count_01(basis, piv, n):
    cnt = 0
    for v in itertools.product((0, 1), repeat=n):
        if in_span(basis, piv, v):
            cnt += 1
    return cnt

results = []
# 1. random integer subspaces
viol = 0
for trial in range(60):
    n = rng.choice([4, 5, 6, 7])
    r = rng.choice([1, 2, 3])
    rows = [[rng.choice([-1, 0, 1, 2]) for _ in range(n)] for _ in range(r)]
    basis, piv = normalise(rows, n)
    if len(basis) < r:
        continue
    c = count_01(basis, piv, n)
    if c > 2 ** len(basis):
        viol += 1
        results.append({"kind": "integer", "n": n, "r": len(basis), "count": c})
    else:
        results.append({"kind": "integer", "n": n, "r": len(basis), "count": c, "ratio": round(c / 2 ** len(basis), 3)})

# 2. random 0/1 subspaces
viol01 = 0
for trial in range(60):
    n = rng.choice([4, 5, 6])
    r = rng.choice([1, 2, 3])
    rows = [[rng.choice([0, 1]) for _ in range(n)] for _ in range(r)]
    basis, piv = normalise(rows, n)
    if len(basis) < r:
        continue
    c = count_01(basis, piv, n)
    if c > 2 ** len(basis):
        viol01 += 1
        results.append({"kind": "01", "n": n, "r": len(basis), "count": c, "VIOLATION": True})

# 3. the sharp family: k disjoint coordinate equalities on 2k coordinates give dim k and exactly 2^k zero-one vectors
extremal = []
for k in [1, 2, 3, 4]:
    n = 2 * k
    rows = []
    for i in range(k):
        v = [0] * n
        v[2 * i] = 1
        v[2 * i + 1] = 1   # span of e_2i + e_2i+1: the "coordinates are equal" family
        rows.append(v)
    basis, piv = normalise(rows, n)
    c = count_01(basis, piv, n)
    extremal.append({"k": k, "n": n, "r": len(basis), "count_01": c, "2^r": 2 ** len(basis),
                     "attains": c == 2 ** len(basis)})

print(json.dumps({
    "integer_subspace_violations": viol,
    "zero_one_subspace_violations": viol01,
    "lemma_holds_in_sample": viol == 0 and viol01 == 0,
    "max_observed_count": max(r["count"] for r in results),
    "extremal_family": extremal,
    "sample": results[:8],
}, indent=2))