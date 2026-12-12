#!/usr/bin/env python3
"""VON-E-047 -- the rank depends on the field: Q versus F_2.

VON-E-046 showed rank_Q(A) = width - 1 <-> all ranks distinct. The dependencies involved are integer relations among
member-set indicators (r_x = r_u + 2 r_w is a dependence over Q but becomes r_x = r_u over F_2). So the rank over F_2 should be
*smaller*, and possibly controlled by a cleaner combinatorial condition.

Measured: rank over Q, rank over F_2, and whether rank_{F_2} has a simple description.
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

def rank_Q(rows):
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

def rank_F2(rows):
    ncols = len(rows[0]) if rows else 0
    rows = [sum((1 << j) for j, v in enumerate(r) if v % 2) for r in rows]
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, len(rows)) if (rows[i] >> c) & 1), None)
        if piv is None: continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(len(rows)):
            if i != r and (rows[i] >> c) & 1:
                rows[i] ^= rows[r]
        r += 1
        if r == len(rows): break
    return r

sets = all_sets_below_rank(5)
diff = 0
stats = {"q_max": 0, "f2_max": 0, "by_width": {}}
examples = []
f2_matches_distinct = 0
for x in sets:
    A = sorted(tc(x), key=rank)
    n = len(A)
    rows = [[1 if (A[i] in A[j]) else 0 for j in range(n)] for i in range(n)]
    rq, rf = rank_Q(rows), rank_F2(rows)
    if rq != rf:
        diff += 1
        if len(examples) < 4 and n <= 5:
            examples.append({"width": n, "Q": rq, "F2": rf,
                             "profile": [rank(v) for v in A]})
    # is rank_F2 <= #distinct nonempty ranks - 1 ?
    distinct_nonempty = len({rank(v) for v in A if v})
    if rf == distinct_nonempty - 1: f2_matches_distinct += 1
    stats["by_width"].setdefault(n, set()).add((rq, rf))

print(json.dumps({
    "population": len(sets),
    "rank_Q_neq_rank_F2": diff,
    "examples_field_dependence": examples,
    "rank_F2_equals_distinct_nonempty_minus_1": f2_matches_distinct,
    "per_width_observed_(rankQ,rankF2)": {str(k): sorted(v) for k, v in sorted(stats["by_width"].items())},
}, indent=2))