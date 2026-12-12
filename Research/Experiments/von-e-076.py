#!/usr/bin/env python3
"""VON-E-076 -- settle the 4x4 case of the unimodularity conjecture by enumerating PATTERNS, not sets.

VON-C-000196: every 2x2 and 3x3 minor of the membership matrix is in {0,+-1}; the first possible violation is 4x4.

Key reduction. A 0/1 matrix is realisable as a submatrix of a membership matrix only if its relation {(i,j) : A[i][j]=1} admits a strict rank
grading -- an assignment of naturals r_i with A[i][j]=1 => r_i < r_j, because v in w forces rank v < rank w. Such an assignment exists iff the
relation is ACYCLIC.

So the 4x4 question is finite and tiny: enumerate the 2^12 = 4096 zero-diagonal 4x4 0/1 patterns, keep those with |det| >= 2, and check whether
each is acyclic. If every such pattern has a cycle, no membership structure realises it and all 4x4 minors are unimodular.
"""
import json
from itertools import product

def det4(m):
    def det3(a):
        return (a[0][0]*(a[1][1]*a[2][2]-a[1][2]*a[2][1])
                - a[0][1]*(a[1][0]*a[2][2]-a[1][2]*a[2][0])
                + a[0][2]*(a[1][0]*a[2][1]-a[1][1]*a[2][0]))
    return sum((-1)**j * m[0][j] * det3([[m[i][k] for k in range(4) if k != j] for i in (1, 2, 3)]) for j in range(4))

def acyclic(edges, n=4):
    """Kahn: is the digraph with these edges acyclic?"""
    indeg = [0] * n
    for (i, j) in edges: indeg[j] += 1
    q = [i for i in range(n) if indeg[i] == 0]
    seen = 0
    while q:
        i = q.pop(); seen += 1
        for (a, b) in edges:
            if a == i:
                indeg[b] -= 1
                if indeg[b] == 0: q.append(b)
    return seen == n

offdiag = [(i, j) for i in range(4) for j in range(4) if i != j]
patterns = 0; big = []; big_acyclic = []
for bits in product([0, 1], repeat=len(offdiag)):
    M = [[0]*4 for _ in range(4)]
    for (i, j), b in zip(offdiag, bits): M[i][j] = b
    patterns += 1
    d = det4(M)
    if abs(d) >= 2:
        edges = [(i, j) for (i, j) in offdiag if M[i][j]]
        big.append({"det": d, "rows": [''.join(map(str, r)) for r in M], "acyclic": acyclic(edges)})
        if acyclic(edges): big_acyclic.append(big[-1])
# --- k >= 5: realisable patterns are acyclic, so sample random DAGs and look for |det| >= 2 ---
import random
random.seed(99)
def det_gen(m):
    n = len(m)
    if n == 1: return m[0][0]
    if n == 2: return m[0][0]*m[1][1] - m[0][1]*m[1][0]
    return sum((-1)**j * m[0][j] * det_gen([[m[i][k] for k in range(n) if k != j] for i in range(1, n)]) for j in range(n))
bigger = {}
for n in (5, 6, 7):
    worst = 0; found = None
    for _ in range(4000):
        perm = list(range(n)); random.shuffle(perm)
        M = [[0]*n for _ in range(n)]
        for a in range(n):
            for b in range(a+1, n):
                if random.random() < 0.45:
                    M[perm[a]][perm[b]] = 1     # acyclic: edges only along a topological order
        d = abs(det_gen(M))
        if d > worst: worst = d; found = M if d >= 2 else found
    bigger[str(n)] = {"samples": 4000, "max_abs_det": worst, "violation": worst >= 2,
                      "witness": [''.join(map(str, r)) for r in found] if found else None}
print(json.dumps({
    "zero_diagonal_4x4_patterns": patterns,
    "patterns_with_abs_det_ge_2": len(big),
    "of_those_ACYCLIC_(realisable)": len(big_acyclic),
    "conclusion": ("all 4x4 minors unimodular: every |det|>=2 pattern is cyclic, hence unrealisable"
                   if not big_acyclic else "REALISABLE violating pattern exists -- TU is FALSE"),
    "example_violating_patterns": big[:3],
    "realisable_violations": big_acyclic[:3],
    "k_5_to_7_random_acyclic_dags": bigger,
}, indent=2))