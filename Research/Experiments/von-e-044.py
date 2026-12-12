#!/usr/bin/env python3
"""VON-E-044 -- is the matrix rank determined by the invariants the library already has?

VON-E-043 refuted rank = width-1. Before hunting for a new formula, test determinism: does any tuple of known invariants
determine the rank?  If some tuple does, the rank is a function of known quantities; if none does, it is genuinely new data.

Features tested (all computable from the set): width, E, #sameRank/2, #distinct ranks, height, #members-of-members, sum |M(v)|^2.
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
feature_names = ["width", "E", "sameRank2", "distinct_ranks", "height", "pairs_of_members", "sum_sq_members"]
seen = {f: {} for f in feature_names}
combos = {}
for x in sets:
    A = sorted(tc(x), key=rank)
    n = len(A)
    r = matrix_rank([[1 if (A[i] in A[j]) else 0 for j in range(n)] for i in range(n)])
    E = sum(len(v) for v in A)
    sr = sum(1 for u in range(n) for v in range(n) if u != v and rank(A[u]) == rank(A[v])) // 2
    vals = {
        "width": n, "E": E, "sameRank2": sr,
        "distinct_ranks": len({rank(v) for v in A}),
        "height": max(rank(v) for v in A),
        "pairs_of_members": sum(1 for u in A for v in A if u in v and len(u) > 0),
        "sum_sq_members": sum(len(v) ** 2 for v in A),
    }
    for f in feature_names:
        d = seen[f].setdefault(vals[f], set())
        d.add(r)
    key = tuple(vals[f] for f in feature_names)
    combos.setdefault(key, set()).add(r)

nondet = {f: sum(1 for v in seen[f].values() if len(v) > 1) for f in feature_names}
print(json.dumps({
    "population": len(sets),
    "nondeterministic_feature_values": nondet,
    "all_features_together_determine_rank": all(len(v) == 1 for v in combos.values()),
    "rank_range": [min(min(v) for v in seen["width"].values()), max(max(v) for v in seen["width"].values())],
}, indent=2))
