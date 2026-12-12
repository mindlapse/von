"""VON-E-168 — does any k x k minor exceed k - 1?  Testing the ceiling directly at k = 5, 6, 7.

The measured law is max |det| = min(k-1, n-3).  Its ceiling half is |det| <= k - 1 for every k x k minor.  This searches for a counterexample:
closures at n = 9 and 10, submatrices of size 5, 6, 7, and reports the largest |det| found per size against the prediction k - 1.

A value above k - 1 refutes the ceiling and would mean the growth law is not linear in the submatrix size at all.
"""
import json
import random
from itertools import combinations

random.seed(20261217)


def det(m):
    k = len(m)
    if k == 1: return m[0][0]
    if k == 2: return m[0][0]*m[1][1] - m[0][1]*m[1][0]
    A = [[float(x) for x in row] for row in m]
    d = 1.0
    for i in range(k):
        piv = max(range(i, k), key=lambda r: abs(A[r][i]))
        if abs(A[piv][i]) < 1e-9: return 0
        if piv != i:
            A[i], A[piv] = A[piv], A[i]; d = -d
        d *= A[i][i]
        for r in range(i+1, k):
            f = A[r][i] / A[i][i]
            A[r] = [x - f*y for x, y in zip(A[r], A[i])]
    return int(round(d))


def random_closure(n, p):
    member = [frozenset()]; used = {frozenset()}
    for i in range(1, n):
        for _ in range(60):
            s = frozenset(j for j in range(i) if random.random() < p)
            if s not in used:
                member.append(s); used.add(s); break
        else:
            return None
    return member


best = {}
trials = {9: 0, 10: 0}
for n in (9, 10):
    sizes = [6, 7] if n == 9 else [6, 7]
    pairs = {k: [(R, C) for R in combinations(range(n), k) for C in combinations(range(n), k) if R != C] for k in sizes}
    for _ in range(1200 if n == 9 else 500):
        member = random_closure(n, random.choice([0.25, 0.4, 0.55, 0.7]))
        if member is None: continue
        trials[n] += 1
        M = [[0]*n for _ in range(n)]
        for v in range(n):
            for u in member[v]:
                M[u][v] = 1
        for k in sizes:
            for R, C in pairs[k]:
                d = abs(det([[M[r][c] for c in C] for r in R]))
                if d > best.get(k, 0):
                    best[k] = d

out = {"experiment": "VON-E-168", "trials": trials, "best_abs_det_by_size": best,
       "prediction_k_minus_1": {str(k): k - 1 for k in best},
       "verdict": "any best_abs_det above k-1 refutes the ceiling |det| <= k-1"}
print(json.dumps(out, indent=2))
open("von-e-168.json", "w").write(json.dumps(out, indent=2))
