"""VON-E-165 — harder search at n = 7: does a det-4 submatrix exist?

`VON-E-164` found max 3 at n = 7 (1500 trials) and 4 at n = 8 (600 trials).  If n - 3 is the law, n = 7 must reach 4.  This searches much harder at
n = 7, and also records the observed maxima against submatrix size k, to see whether the pattern tracks k - 1 instead.
"""
import json
import random
from itertools import combinations

random.seed(20261215)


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
    member = [frozenset()]
    used = {frozenset()}
    for i in range(1, n):
        tries = 0
        while True:
            s = frozenset(j for j in range(i) if random.random() < p)
            if s not in used:
                member.append(s); used.add(s); break
            tries += 1
            if tries > 50: return None
    return member


n = 7
best_by_k = {}
trials = 0
for _ in range(30000):
    member = random_closure(n, random.choice([0.3, 0.45, 0.6, 0.75]))
    if member is None: continue
    trials += 1
    M = [[0]*n for _ in range(n)]
    for v in range(n):
        for u in member[v]:
            M[u][v] = 1
    for size in (4, 5):
        for R in combinations(range(n), size):
            for C in combinations(range(n), size):
                if R == C: continue
                d = abs(det([[M[r][c] for c in C] for r in R]))
                if d > best_by_k.get(size, 0):
                    best_by_k[size] = d

out = {"experiment": "VON-E-165", "n": n, "trials": trials, "best_by_submatrix_size": best_by_k,
       "verdict": "4 anywhere at n=7 supports max = n-3; 3 everywhere means the growth is not n-3"}
print(json.dumps(out, indent=2))
open("von-e-165.json", "w").write(json.dumps(out, indent=2))
