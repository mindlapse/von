"""VON-E-162 — complete enumeration of closures at size 5 and 6: what is the true ceiling of |det|?

A closure of size n is, up to relabelling, a sequence of n distinct member sets with members drawn from strictly lower indices (rank-strictness).
That makes the family finite and enumerable: node 0 is the empty set, node i's member set is any subset of {0..i-1} not already used.

For every such closure, every square submatrix with rows != cols is examined.  Reports the determinant distribution: is |det| = 3 ever reached?
"""
import json
from itertools import combinations

def det(m):
    k = len(m)
    if k == 1: return m[0][0]
    if k == 2: return m[0][0]*m[1][1] - m[0][1]*m[1][0]
    t = 0
    for j in range(k):
        minor = [[m[i][x] for x in range(k) if x != j] for i in range(1, k)]
        t += ((-1)**j) * m[0][j] * det(minor)
    return t


def closures(n):
    """All closures of size n as tuples of frozensets of member indices."""
    out = []

    def rec(i, used, cur):
        if i == n:
            out.append(tuple(cur)); return
        for m in range(0, i + 1):
            for combo in combinations(range(i), m):
                fs = frozenset(combo)
                if fs in used: continue
                rec(i + 1, used | {fs}, cur + [fs])

    rec(1, {frozenset()}, [frozenset()])
    return out


report = {}
for n in (5, 6):
    dist = {}
    total = 0
    for cl in closures(n):
        total += 1
        M = [[0]*n for _ in range(n)]
        for v in range(n):
            for u in cl[v]:
                M[u][v] = 1
        local = 0
        for size in range(2, n + 1):
            for R in combinations(range(n), size):
                for C in combinations(range(n), size):
                    if R == C: continue
                    d = abs(det([[M[r][c] for c in C] for r in R]))
                    local = max(local, d)
        dist[local] = dist.get(local, 0) + 1
    report[n] = {"closures": total, "max_abs_det_distribution": {str(k): v for k, v in sorted(dist.items())}}

out = {"experiment": "VON-E-162", "by_size": report,
       "verdict": "a key >= 3 in any distribution refutes the ceiling |det| <= 2"}
print(json.dumps(out, indent=2)[:900])
open("von-e-162.json", "w").write(json.dumps(out, indent=2))
