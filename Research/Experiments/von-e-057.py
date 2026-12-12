#!/usr/bin/env python3
"""VON-E-057 -- is the nullity a function of the LEVEL-SIZE PROFILE?

`VON-C-000150` shows the matrix rank is not determined by the seven-tuple (width, E, sameRank/2, #distinct ranks, height,
member-pairs, sum |M|^2). `VON-C-000173` observed nullity = max_i |L_i| for 65,184 of 65,536 sets, and I then claimed such a formula
"must fail somewhere" citing VON-C-000150 -- but that is an overreach: max_i |L_i| uses MORE profile information than the seven-tuple.

The honest question: is nullity determined by the level-size multiset alone? Group all sets below rank 5 by their rank profile and check
whether the nullity is constant on each group.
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

groups = {}
for x in all_sets_below_rank(5):
    V = sorted(tc(x), key=rank); n = len(V)
    rows = [[1 if (V[i] in V[j]) else 0 for j in range(n)] for i in range(n)]
    nul = n - rankF2(rows)
    prof = tuple(sorted(Counter(rank(v) for v in V).values()))
    groups.setdefault(prof, set()).add(nul)

ambiguous = {p: sorted(v) for p, v in groups.items() if len(v) > 1}
print(json.dumps({
    "population": 65536,
    "distinct_profiles": len(groups),
    "profiles_with_more_than_one_nullity": len(ambiguous),
    "examples_of_ambiguity": {str(k): v for k, v in list(ambiguous.items())[:6]},
    "nullity_is_a_function_of_the_profile": len(ambiguous) == 0,
}, indent=2))