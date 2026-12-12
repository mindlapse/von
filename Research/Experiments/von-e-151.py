"""VON-E-151 — the -000199 witness is not transitive, so it is not a membership matrix of a closure.

Facts in the witness: 0in2, 0in4, 1in2, 1in3, 2in3, 2in4 (rows {0,1,2}, cols {2,3,4}).  Transitivity requires 0in2 & 2in3 => 0in3, and 1in2 & 2in4
=> 1in4; the witness sets both to 0.  This script checks that, then asks the question the witness was supposed to answer for TRANSITIVE relations:
over random posets of 6-7 nodes, is any square submatrix's |det| >= 2?
"""
import json
import random
from itertools import combinations
from fractions import Fraction

random.seed(20261211)

FACTS = [(0, 2), (0, 4), (1, 2), (1, 3), (2, 3), (2, 4)]
rows, cols = [0, 1, 2], [2, 3, 4]

# 1. transitivity of the witness
S = set(FACTS)
viol = [(a, b, c) for (a, b) in FACTS for (b2, c) in FACTS if b2 == b and (a, c) not in S]
print("transitivity violations in the -000199 witness:", viol[:6], "... total", len(viol))

# 2. random posets, |det| of every square submatrix
def det(m):
    k = len(m)
    if k == 0: return 1
    if k == 1: return m[0][0]
    A = [[Fraction(x) for x in r] for r in m]
    d = Fraction(1)
    for i in range(k):
        piv = next((r for r in range(i, k) if A[r][i] != 0), None)
        if piv is None: return 0
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
            d = -d
        d *= A[i][i]
        inv = A[i][i]
        for r in range(i+1, k):
            if A[r][i] != 0:
                f = A[r][i] / inv
                A[r] = [x - f*y for x, y in zip(A[r], A[i])]
    return int(d)


def random_poset(n, p=0.5):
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


best = 0
witness = None
checked = 0
for _ in range(150):
    n = random.choice([6, 7])
    M = random_poset(n)
    for size in range(2, n+1):
        for R in combinations(range(n), size):
            for C in combinations(range(n), size):
                if R == C: continue
                d = det([[M[r][c] for c in C] for r in R])
                checked += 1
                if abs(d) > best:
                    best = abs(d); witness = {"n": n, "size": size, "rows": list(R), "cols": list(C), "det": d}
out = {"experiment": "VON-E-151",
       "witness_transitivity_violations": len(viol),
       "submatrices_checked": checked, "max_abs_det_transitive": best, "witness": witness,
       "verdict": "if witness_transitivity_violations > 0 the -000199 witness is unrealisable; if max_abs_det_transitive == 1 the closure matrix is TU-like"}
print(json.dumps(out, indent=2)[:900])
open("von-e-151.json", "w").write(json.dumps(out, indent=2))
