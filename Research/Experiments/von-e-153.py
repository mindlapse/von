"""VON-E-153 — a large targeted search for |det| >= 2 among square submatrices of TRANSITIVE relations.

`VON-E-151` checked 287,444 submatrices over 150 random posets and found none.  That is not much evidence for a TU conjecture: `-000200` measured det-2
frequency at 0.03% of minors, so 150 posets could easily miss it.  This runs thousands of posets at 6-7 nodes with a fast modular determinant, then
confirms any candidate exactly.
"""
import json
import random
from itertools import combinations

random.seed(20261212)
P = (1 << 61) - 1


def det_mod(m):
    k = len(m)
    if k == 0: return 1
    A = [[x % P for x in row] for row in m]
    d = 1
    for i in range(k):
        piv = next((r for r in range(i, k) if A[r][i] % P), None)
        if piv is None: return 0
        A[i], A[piv] = A[piv], A[i]
        if piv != i: d = -d
        d = d * A[i][i] % P
        inv = pow(A[i][i], P - 2, P)
        for r in range(i+1, k):
            if A[r][i]:
                f = A[r][i] * inv % P
                A[r] = [(x - f*y) % P for x, y in zip(A[r], A[i])]
    return d % P


def det_exact(m):
    k = len(m)
    if k == 1: return m[0][0]
    if k == 2: return m[0][0]*m[1][1] - m[0][1]*m[1][0]
    t = 0
    for j in range(k):
        minor = [[m[i][x] for x in range(k) if x != j] for i in range(1, k)]
        t += ((-1)**j) * m[0][j] * det_exact(minor)
    return t


def random_poset(n, p):
    order = list(range(n)); random.shuffle(order)
    M = [[0]*n for _ in range(n)]
    for a in range(n):
        for b in range(a+1, n):
            if random.random() < p:
                M[order[a]][order[b]] = 1
    for k in range(n):
        for i in range(n):
            if M[i][k]:
                for j in range(n):
                    if M[k][j]: M[i][j] = 1
    return M


hits = []
checked = 0
for trial in range(2500):
    n = random.choice([6, 7])
    p = random.choice([0.3, 0.45, 0.6])
    M = random_poset(n, p)
    # skip non-extensional relations (duplicate columns)
    cols = [tuple(M[i][j] for i in range(n)) for j in range(n)]
    if len(set(cols)) != n: continue
    for size in (2, 3, 4):
        for R in combinations(range(n), size):
            for C in combinations(range(n), size):
                if R == C: continue
                sub = [[M[r][c] for c in C] for r in R]
                checked += 1
                dm = det_mod(sub)
                if dm not in (0, 1, P - 1):
                    d = det_exact(sub)
                    if abs(d) >= 2:
                        hits.append({"n": n, "size": size, "rows": list(R), "cols": list(C), "det": d, "M": M})
                        if len(hits) > 40: break
            if len(hits) > 40: break
        if len(hits) > 40: break
    if len(hits) > 40: break

out = {"experiment": "VON-E-153", "submatrices_checked": checked, "hits": len(hits),
       "first_hit": hits[0] if hits else None,
       "verdict": "hits > 0 REFUTES the total-unimodularity conjecture for closures"}
print(json.dumps(out, indent=2)[:1400])
open("von-e-153.json", "w").write(json.dumps(out, indent=2))
