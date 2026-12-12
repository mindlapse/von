"""VON-E-180 — is the cost transpose-symmetric, and does it stratify by rank?

Two questions about the cost `m(A)` of a `k x k` 0/1 pattern (minimum closure nodes, repetitions allowed, complete to closure size 6 for k <= 3):

  (1) DUALIZATION: `A` and `A^T` are realised by swapping the roles of rows and columns.  Is `m(A) = m(A^T)`?  The construction of `-000178` is
      asymmetric (chain rows, free columns), so the true minimum need not be.

  (2) RANK: the floor `k` is entirely singular (`VON-C-000356`).  Does the next layer stratify by rank rather than by singularity alone?
"""
import json
from itertools import combinations, combinations_with_replacement


def cl(s):
    seen, stack = set(), [s]
    while stack:
        x = stack.pop()
        if x in seen:
            continue
        seen.add(x)
        stack.extend(x)
    return seen


NMAX = 6
by_size = {1: [frozenset()]}
known = [frozenset()]
for n in range(2, NMAX + 1):
    out = []
    for m in range(1, n):
        for combo in combinations(known, m):
            S = frozenset(combo)
            if len(cl(S)) == n:
                out.append(S)
    ded = list(dict.fromkeys(out))
    by_size[n] = ded
    known.extend(ded)


def rank_q(M, k):
    A = [[float(x) for x in row] for row in M]
    r = 0
    for c in range(k):
        piv = None
        for i in range(r, k):
            if abs(A[i][c]) > 1e-9:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][c]
        for i in range(k):
            if i != r and abs(A[i][c]) > 1e-12:
                f = A[i][c] / pv
                A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        r += 1
    return r


min_bare = {}
for n in range(1, NMAX + 1):
    for S in by_size.get(n, []):
        nodes = sorted(cl(S), key=repr)
        M = [[1 if nodes[i] in nodes[j] else 0 for j in range(n)] for i in range(n)]
        for k in range(2, min(5, n) + 1):
            for R in combinations_with_replacement(range(n), k):
                for C in combinations_with_replacement(range(n), k):
                    pat = tuple(tuple(M[r][c] for c in C) for r in R)
                    if pat not in min_bare:
                        min_bare[pat] = n

report = {}
for k in (2, 3):
    pats = {p: n for p, n in min_bare.items() if len(p) == k}
    # transpose symmetry
    asym = [(p, n, pats.get(tuple(zip(*p)))) for p, n in pats.items()
            if pats.get(tuple(zip(*p))) not in (None, n)]
    # rank stratification
    by_rank = {}
    for p, n in pats.items():
        r = rank_q([list(row) for row in p], k)
        by_rank.setdefault(r, {})
        by_rank[r][n] = by_rank[r].get(n, 0) + 1
    report[k] = {
        "patterns": len(pats),
        "transpose_asymmetric": len(asym),
        "examples_asymmetric": [(p, n, t) for p, n, t in asym[:3]],
        "min_cost_by_rank": {str(r): {"min": min(v), "max": max(v), "dist": dict(sorted(v.items()))}
                             for r, v in sorted(by_rank.items())},
        "k_plus_1": k + 1,
    }
    print(json.dumps({str(k): {"patterns": report[k]["patterns"],
                               "transpose_asymmetric": report[k]["transpose_asymmetric"],
                               "min_by_rank": {r: v["min"] for r, v in report[k]["min_cost_by_rank"].items()}}}, indent=1))
json.dump({str(k): v for k, v in report.items()}, open("von-e-180.json", "w"), indent=2, default=str)
