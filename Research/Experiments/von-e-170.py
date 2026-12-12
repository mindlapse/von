"""VON-E-170 — does the closure structure restrict the determinant at all?

Known maxima of |det| over ALL 0/1 matrices of order k: 1, 1, 2, 3, 5, 9, 32 for k = 1..7 (the classical maximal-determinant problem).
Measured values from closure submatrices: k=3:2, k=4:3, k=5:4, k=6:>=7, k=7:>=9.

At k = 3, 4 we MATCH the unrestricted maximum.  This pushes k = 5 and k = 6 to see whether closures can reach 5 and 9.
"""
import json
import random
from itertools import combinations

random.seed(20261219)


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
        for _ in range(80):
            s = frozenset(j for j in range(i) if random.random() < p)
            if s not in used:
                member.append(s); used.add(s); break
        else:
            return None
    return member


best = {5: 0, 6: 0}
witness = {}
trials = 0
for n in (8, 9):
    pairs = {k: [(R, C) for R in combinations(range(n), k) for C in combinations(range(n), k) if R != C]
             for k in (5, 6) if k <= n - 2}
    for _ in range(4000):
        member = random_closure(n, random.choice([0.35, 0.5, 0.65, 0.8]))
        if member is None: continue
        trials += 1
        M = [[0]*n for _ in range(n)]
        for v in range(n):
            for u in member[v]:
                M[u][v] = 1
        for k, plist in pairs.items():
            for R, C in plist:
                d = abs(det([[M[r][c] for c in C] for r in R]))
                if d > best[k]:
                    best[k] = d
                    witness[k] = {"n": n, "rows": list(R), "cols": list(C),
                                  "member_sets": [sorted(x) for x in member], "det": d}
        if best.get(5, 0) >= 5 and best.get(6, 0) >= 9:
            break

out = {"experiment": "VON-E-170", "trials": trials, "best": best,
       "unrestricted_01_maxima": {str(k): v for k, v in {5: 5, 6: 9}.items()},
       "witness": witness,
       "verdict": "reaching 5 and 9 means closures attain the unrestricted 0/1 maxima"}
print(json.dumps(out, indent=2)[:1100])
open("von-e-170.json", "w").write(json.dumps(out, indent=2))
