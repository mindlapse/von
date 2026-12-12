"""VON-E-166 — the prediction at n = 8: a 6x6 submatrix with |det| = 5.

`VON-C-000340` refines the growth law to: max |det| of a k x k submatrix of an n-node closure = min(k-1, n-3).  At n = 8 that predicts 5, reached by a
6x6.  Det 5 needs at least a 5x5 in principle, but min(k-1, n-3) caps a 5x5 at 4, so the 6x6 is the only candidate.  Searching 6x6 submatrices only.
"""
import json
import random
from itertools import combinations

random.seed(20261216)


def det(m):
    k = len(m)
    if k == 1: return m[0][0]
    if k == 2: return m[0][0]*m[1][1] - m[0][1]*m[1][0]
    A = [[float(x) for x in row] for row in m]
    d = 1.0
    for i in range(k):
        piv = max(range(i, k), key=lambda r: abs(A[r][i]))
        if abs(A[piv][i]) < 1e-12: return 0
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


n = 8
best = 0
best_info = None
trials = 0
pairs = [(R, C) for R in combinations(range(n), 6) for C in combinations(range(n), 6) if R != C]
for _ in range(9000):
    member = random_closure(n, random.choice([0.3, 0.45, 0.6, 0.75]))
    if member is None: continue
    trials += 1
    M = [[0]*n for _ in range(n)]
    for v in range(n):
        for u in member[v]:
            M[u][v] = 1
    for R, C in pairs:
        d = abs(det([[M[r][c] for c in C] for r in R]))
        if d > best:
            best = d
            best_info = {"rows": list(R), "cols": list(C), "member_sets": [sorted(x) for x in member], "det": d}
            if best >= 5: break
    if best >= 5: break

out = {"experiment": "VON-E-166", "n": n, "trials": trials, "best_abs_det_6x6": best, "witness": best_info,
       "prediction": 5, "verdict": "5 supports min(k-1, n-3); 4 or less leaves it unconfirmed"}
print(json.dumps(out, indent=2)[:900])
open("von-e-166.json", "w").write(json.dumps(out, indent=2))
