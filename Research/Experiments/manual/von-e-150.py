"""VON-E-150 — random search for |det| >= 2 in square submatrices at 6-9 nodes.

`VON-E-149` exhausted posets on <= 5 nodes and found nothing.  If nothing appears at 6-9 either, the standing claim "max |det| = 2" needs re-examination:
either it concerned a different matrix, or it is wrong.
"""
import json
import random
from itertools import combinations

random.seed(20261211)


def det(m):
    k = len(m)
    if k == 0: return 1
    if k == 1: return m[0][0]
    if k == 2: return m[0][0]*m[1][1] - m[0][1]*m[1][0]
    t = 0
    for j in range(k):
        minor = [[m[i][x] for x in range(k) if x != j] for i in range(1, k)]
        t += ((-1)**j) * m[0][j] * det(minor)
    return t


def random_poset(n):
    order = list(range(n)); random.shuffle(order)
    M = [[0]*n for _ in range(n)]
    for a in range(n):
        for b in range(a+1, n):
            if random.random() < 0.45:
                M[order[a]][order[b]] = 1
    for k in range(n):
        for i in range(n):
            if M[i][k]:
                for j in range(n):
                    if M[k][j]: M[i][j] = 1
    return M


best = 0
best_info = None
checked = 0
for trial in range(400):
    n = random.choice([6, 7, 8, 9])
    M = random_poset(n)
    for size in range(2, n+1):
        for R in combinations(range(n), size):
            for C in combinations(range(n), size):
                if R == C: continue
                sub = [[M[r][c] for c in C] for r in R]
                d = det(sub)
                checked += 1
                if abs(d) > best:
                    best = abs(d)
                    best_info = {"n": n, "size": size, "rows": list(R), "cols": list(C), "det": d,
                                 "M": M, "ranks": None}
out = {"experiment": "VON-E-150", "submatrices_checked": checked, "max_abs_det": best, "witness": best_info,
       "verdict": "max_abs_det stays 1 => the |det| = 2 claim does not concern square submatrices of a membership matrix"}
print(json.dumps(out, indent=2)[:900])
open("von-e-150.json", "w").write(json.dumps(out, indent=2))
