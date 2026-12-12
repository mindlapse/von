#!/usr/bin/env python3
"""VON-E-043 (part 2) -- what IS the rank of the membership matrix?

Part 1 refuted rank = width - 1 (65 460 / 65 536 violations). The rows are the indicators of the vertices' member sets, so the rank
is the dimension of the span of those indicators. Candidate descriptions tested here:

  (a) rank == number of distinct nonempty member sets
  (b) rank == number of vertices minus the number that are "redundant" in the sense of being a Boolean combination
  (c) rank == width - 1 - #sameRank / 2       (does the defect predict it?)
  (d) some function of E
"""
import json
from itertools import combinations
from fractions import Fraction

def all_sets_below_rank(n):
    all_sets = [frozenset()]
    for _ in range(n - 1):
        prev = list(all_sets)
        all_sets = [frozenset(c) for k in range(len(prev) + 1) for c in combinations(prev, k)]
    return all_sets

def tc(x):
    seen, stack = {x}, [x]
    while stack:
        a = stack.pop()
        for y in a:
            if y not in seen:
                seen.add(y); stack.append(y)
    return seen

_c = {}
def rank(x):
    if x in _c: return _c[x]
    r = 0 if not x else 1 + max(rank(y) for y in x)
    _c[x] = r
    return r

def matrix_rank(rows):
    m = [list(map(Fraction, r)) for r in rows]
    nrows, ncols = len(m), (len(m[0]) if m else 0)
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, nrows) if m[i][c] != 0), None)
        if piv is None: continue
        m[r], m[piv] = m[piv], m[r]
        pv = m[r][c]
        m[r] = [x / pv for x in m[r]]
        for i in range(nrows):
            if i != r and m[i][c] != 0:
                f = m[i][c]
                m[i] = [a - f * b for a, b in zip(m[i], m[r])]
        r += 1
        if r == nrows: break
    return r

sets = all_sets_below_rank(5)
test = {"distinct_member_sets": 0, "defect_formula": 0, "width_minus_1": 0}
pairs = []
for x in sets:
    A = sorted(tc(x), key=rank)
    n = len(A)
    rows = [[1 if (A[i] in A[j]) else 0 for j in range(n)] for i in range(n)]
    r = matrix_rank(rows)
    distinct = len({v for v in A if v})          # distinct nonempty vertices (as sets)
    sr = sum(1 for u in range(n) for v in range(n) if u != v and rank(A[u]) == rank(A[v]))
    if r != distinct - 1:                        # rank vs #distinct nonempty minus 1
        test["distinct_member_sets"] += 1
    if r != n - 1 - sr // 2:
        test["defect_formula"] += 1
    if r != n - 1:
        test["width_minus_1"] += 1
    pairs.append((n, r, distinct, sr // 2))

print(json.dumps({
    "population": len(sets),
    "violations": test,
    "sample": sorted(set(pairs))[:24],
    "note": "(width, rank, #distinct-nonempty, sameRank/2)",
}, indent=2))
