"""VON-E-160 — minimum closure size for a |det| >= 2 minor, using the CORRECT model.

Correct model (VON-C-000337): a closure is rank-strict, irreflexive, extensional and closed under members — NOT transitively closed as a relation.  A
random closure of size k is generated as: node 0 = the empty set; node i = a subset of the nodes below it; all member sets distinct (extensionality).
Then T = {node 0, ..., node k-1} is a transitive set with |tc T| = k, and the matrix is A[u][v] = [u in v].

Reported: for each k, the maximum |det| over all square submatrices (rows != cols) over many random closures.
"""
import json
import random
from itertools import combinations

random.seed(20261213)


def det(m):
    k = len(m)
    if k == 1: return m[0][0]
    if k == 2: return m[0][0]*m[1][1] - m[0][1]*m[1][0]
    t = 0
    for j in range(k):
        minor = [[m[i][x] for x in range(k) if x != j] for i in range(1, k)]
        t += ((-1)**j) * m[0][j] * det(minor)
    return t


def random_closure(k, p=0.5):
    """Distinct member sets, each a subset of lower-indexed nodes."""
    member = [set()]
    for i in range(1, k):
        while True:
            s = {j for j in range(i) if random.random() < p}
            if s not in [frozenset(m) for m in member]:
                member.append(s)
                break
    return member


results = {}
for k in range(4, 10):
    best = 0
    best_info = None
    for _ in range(4000):
        member = random_closure(k)
        n = k
        M = [[0]*n for _ in range(n)]
        for v in range(n):
            for u in member[v]:
                M[u][v] = 1
        for size in (2, 3):
            for R in combinations(range(n), size):
                for C in combinations(range(n), size):
                    if R == C: continue
                    d = det([[M[r][c] for c in C] for r in R])
                    if abs(d) > best:
                        best = abs(d)
                        best_info = {"size": size, "rows": list(R), "cols": list(C),
                                     "member_sets": [sorted(m) for m in member], "det": d}
        if best >= 2:
            break
    results[k] = {"max_abs_det": best, "witness": best_info if best >= 2 else None}

out = {"experiment": "VON-E-160", "per_size": results,
       "least_k_with_det2": min([k for k in results if results[k]["max_abs_det"] >= 2], default=None),
       "verdict": "least_k_with_det2 is the minimal closure size, if the search found one"}
print(json.dumps(out, indent=2)[:1600])
open("von-e-160.json", "w").write(json.dumps(out, indent=2))
