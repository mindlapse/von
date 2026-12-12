#!/usr/bin/env python3
"""VON-E-056 -- nullity is at least the size of the HIGHEST REPEATED LEVEL.

The proof strategy assembled from VON-C-000170 (level reduction), VON-C-000172 (top weighted level is repeated) gives:

  * every nonzero kernel vector is supported on levels <= r, where r is the highest repeated level
    (its top weighted level must be repeated, hence <= r);
  * the constraints at ranks >= r are vacuous for such vectors (anything containing a vertex of rank >= r has larger rank);
  * so the effective system has N_r unknowns and at most N_r - |L_r| constraints, whence nullity >= |L_r|.

This experiment tests the resulting quantitative claim, which is STRONGER than (nullity >= 2 whenever a level repeats).
"""
import json
from itertools import combinations
from collections import Counter

def all_sets_below_rank(n):
    s = [frozenset()]
    for _ in range(n - 1):
        p = list(s)
        s = [frozenset(c) for k in range(len(p) + 1) for c in combinations(p, k)]
    return s

def tc(x):
    seen, st = {x}, [x]
    while st:
        a = st.pop()
        for y in a:
            if y not in seen:
                seen.add(y); st.append(y)
    return seen

_c = {}
def rank(x):
    if x in _c: return _c[x]
    r = 0 if not x else 1 + max(rank(y) for y in x)
    _c[x] = r; return r

def rankF2(rows):
    n = len(rows[0]) if rows else 0
    rs = [sum((1 << j) for j, v in enumerate(r) if v % 2) for r in rows]; r = 0
    for c in range(n):
        p = next((i for i in range(r, len(rs)) if (rs[i] >> c) & 1), None)
        if p is None: continue
        rs[r], rs[p] = rs[p], rs[r]
        for i in range(len(rs)):
            if i != r and (rs[i] >> c) & 1: rs[i] ^= rs[r]
        r += 1
    return r

sets = all_sets_below_rank(5)
viol = 0
examples = []
no_repeat = sharp_ok = 0
gap_hist = Counter()
for x in sets:
    V = sorted(tc(x), key=rank); n = len(V)
    rows = [[1 if (V[i] in V[j]) else 0 for j in range(n)] for i in range(n)]
    nullity = n - rankF2(rows)
    levels = Counter(rank(v) for v in V)
    repeated = [lvl for lvl, k in levels.items() if k >= 2]
    if not repeated:
        no_repeat += 1
        if nullity == 1: sharp_ok += 1
        continue
    r = max(repeated)
    bound = levels[r]
    gap_hist[nullity - bound] += 1
    if nullity < bound:
        viol += 1
        if len(examples) < 5:
            examples.append({"width": n, "profile": sorted(levels.items()), "nullity": nullity, "bound": bound})

print(json.dumps({
    "population": len(sets),
    "sets_with_no_repeated_level": no_repeat,
    "of_those_with_nullity_1": sharp_ok,
    "violations_of_nullity_ge_level_size": viol,
    "gap_distribution_nullity_minus_bound": dict(sorted(gap_hist.items())),
    "examples": examples,
    "claim": "nullity >= |highest repeated level| (implies : nullity >= 2 when any level repeats)",
}, indent=2))
