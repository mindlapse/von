"""VON-E-164 — is max |det| = n - 3?  Random search at n = 7 and 8.

Complete enumeration gives 1, 2, 3 at n = 4, 5, 6 (`-000338`, `-000339`).  Full enumeration at n = 7 is ~200k closures, too slow in this form, so
this samples random closures and reports the largest |det| found, over submatrices of size 3-5 (a det of 4 cannot need a larger submatrix if the
pattern is the same shape as the 3x3 and 4x4 witnesses, which are minimal in their rows).

A maximum of 4 at n = 7 supports `max |det| = n - 3`; 3 at n = 7 would refute it (stalling), 5 would refute it upward.
"""
import json
import random
from itertools import combinations

random.seed(20261214)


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


def det_int(m):
    k = len(m)
    if k == 1: return m[0][0]
    if k == 2: return m[0][0]*m[1][1] - m[0][1]*m[1][0]
    t = 0
    for j in range(k):
        minor = [[m[i][x] for x in range(k) if x != j] for i in range(1, k)]
        t += ((-1)**j) * m[0][j] * det_int(minor)
    return t


def random_closure(n, p):
    member = [frozenset()]
    used = {frozenset()}
    for i in range(1, n):
        while True:
            s = frozenset(j for j in range(i) if random.random() < p)
            if s not in used:
                member.append(s); used.add(s); break
    return member


report = {}
for n in (7, 8):
    best = 0
    best_info = None
    trials = 1500 if n == 7 else 600
    for _ in range(trials):
        member = random_closure(n, random.choice([0.35, 0.5, 0.65]))
        M = [[0]*n for _ in range(n)]
        for v in range(n):
            for u in member[v]:
                M[u][v] = 1
        for size in (3, 4, 5):
            if size > n: continue
            for R in combinations(range(n), size):
                for C in combinations(range(n), size):
                    if R == C: continue
                    sub = [[M[r][c] for c in C] for r in R]
                    d = det(sub)
                    if abs(d) > best:
                        best = abs(d)
                        best_info = {"size": size, "rows": list(R), "cols": list(C),
                                     "member_sets": [sorted(x) for x in member], "det": d}
    report[n] = {"trials": trials, "max_abs_det": best, "witness": best_info}

out = {"experiment": "VON-E-164", "by_size": report,
       "prediction": "max |det| = n - 3 gives 4 at n=7 and 5 at n=8",
       "verdict": "compare max_abs_det against the prediction"}
print(json.dumps(out, indent=2)[:1200])
open("von-e-164.json", "w").write(json.dumps(out, indent=2))
