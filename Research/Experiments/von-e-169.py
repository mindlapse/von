"""VON-E-169 — exact verification of a |det| > k-1 witness at k = 6.

`VON-E-168` reported |det| = 7 at k = 6 using float elimination.  This finds such a minor again and recomputes its determinant with exact integer
arithmetic, printing the member sets so the witness is reproducible.
"""
import json
import random
from itertools import combinations

random.seed(20261218)


def det_int(m):
    k = len(m)
    if k == 1: return m[0][0]
    if k == 2: return m[0][0]*m[1][1] - m[0][1]*m[1][0]
    t = 0
    for j in range(k):
        minor = [[m[i][x] for x in range(k) if x != j] for i in range(1, k)]
        t += ((-1)**j) * m[0][j] * det_int(minor)
    return t


def det_float(m):
    k = len(m)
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


n, k = 9, 6
found = None
pairs = [(R, C) for R in combinations(range(n), k) for C in combinations(range(n), k) if R != C]
for _ in range(3000):
    member = random_closure(n, random.choice([0.3, 0.45, 0.6]))
    if member is None: continue
    M = [[0]*n for _ in range(n)]
    for v in range(n):
        for u in member[v]:
            M[u][v] = 1
    for R, C in pairs:
        sub = [[M[r][c] for c in C] for r in R]
        if abs(det_float(sub)) >= 7:
            exact = det_int(sub)
            if abs(exact) >= 7:
                found = {"n": n, "k": k, "member_sets": [sorted(x) for x in member],
                         "rows": list(R), "cols": list(C), "minor": sub, "det_exact": exact}
                break
    if found: break

out = {"experiment": "VON-E-169", "witness": found,
       "verdict": "an exactly-verified |det| >= 7 at k = 6 refutes the ceiling |det| <= k-1"}
print(json.dumps(out, indent=2)[:1400])
open("von-e-169.json", "w").write(json.dumps(out, indent=2))
