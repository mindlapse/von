#!/usr/bin/env python3
"""VON-E-046 -- when is the matrix rank maximal?  rank(A) = width - 1.

VON-C-000151 proved rank <= width - 1 and showed the bound is sharp at the numerals. Three candidate characterisations of the
sharp case are tested on all 65,536 sets below rank 5:

  H1  rank = width - 1   <->   all vertices have distinct ranks (the rank profile is injective)
  H2  rank = width - 1   <->   x is a von Neumann numeral (expected FALSE: {∅,{∅}} has distinct ranks but is not a numeral)
  H3  rank               >=   #distinct ranks - 1     (a lower bound in terms of profile information)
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

def vnum(n):
    s = frozenset()
    for _ in range(n):
        s = s | {s}
    return s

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
stats = {"H1_wrong": 0, "H2_wrong": 0, "H3_wrong": 0, "sharp": 0, "numeral_and_sharp": 0,
         "sharp_not_numeral": [], "distinct_but_not_sharp": []}
for x in sets:
    A = sorted(tc(x), key=rank)
    n = len(A)
    rk = matrix_rank([[1 if (A[i] in A[j]) else 0 for j in range(n)] for i in range(n)])
    ranks = [rank(v) for v in A]
    distinct = len(set(ranks)) == n
    sharp = (rk == n - 1)
    isnum = (x == vnum(rank(x)))
    if sharp: stats["sharp"] += 1
    if isnum and sharp: stats["numeral_and_sharp"] += 1
    if sharp != distinct: stats["H1_wrong"] += 1
    if sharp != isnum:
        stats["H2_wrong"] += 1
        if sharp and not isnum and len(stats["sharp_not_numeral"]) < 3:
            stats["sharp_not_numeral"].append({"width": n, "set_rank": rank(x),
                                               "rank_profile": sorted(ranks)})
        if distinct and not sharp and len(stats["distinct_but_not_sharp"]) < 3:
            stats["distinct_but_not_sharp"].append({"width": n, "set_rank": rank(x), "matrix_rank": rk})
    if rk < len(set(ranks)) - 1: stats["H3_wrong"] += 1

print(json.dumps({
    "population": len(sets),
    "sharp_instances": stats["sharp"],
    "numerals": stats["numeral_and_sharp"],
    "H1_rank_max_iff_distinct_ranks_violations": stats["H1_wrong"],
    "H2_rank_max_iff_numeral_violations": stats["H2_wrong"],
    "sharp_but_not_numeral_examples": stats["sharp_not_numeral"],
    "distinct_but_not_sharp_examples": stats["distinct_but_not_sharp"],
    "H3_rank_ge_distinct_minus_1_violations": stats["H3_wrong"],
}, indent=2))
