#!/usr/bin/env python3
"""VON-E-058 -- what decides the nullity on the profile (1,1,1,2,2)?

VON-C-000174 / . Profile (1,1,1,2,2): five levels of sizes 1,1,1,2,2; width 7. Nullity is 2 for some sets and 3 for others.
Candidate discriminator: are the two vertices of a doubleton level TWINS below it (same members at lower ranks)? If so the columns of the
lower part are duplicated and the kernel gains a dimension -- which would explain exactly a +1.

Tested: for every set with that profile, compute (nullity, twin-below indicators of level 2 and level 3).
"""
import json
from itertools import combinations
from collections import Counter, defaultdict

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

rows_out = []
for x in all_sets_below_rank(5):
    V = sorted(tc(x), key=rank)
    prof = tuple(sorted(Counter(rank(v) for v in V).values()))
    if prof != (1, 1, 1, 2, 2):
        continue
    n = len(V)
    A = [[1 if (V[i] in V[j]) else 0 for j in range(n)] for i in range(n)]
    nul = n - rankF2(A)
    levels = defaultdict(list)
    for idx, v in enumerate(V):
        levels[rank(v)].append(idx)
    # twin-below: for a doubleton level, do the two vertices have identical member sets among LOWER ranks?
    def twins(r):
        i, j = levels[r]
        return all(A[a][i] == A[a][j] for a in range(n) if rank(V[a]) < r)
    rows_out.append({"nullity": nul, "twins_L2": twins(2), "twins_L3": twins(3),
                     "L2_share_below": sorted([V[i] for i in levels[2]], key=lambda s: sorted(map(id, s)))[0] is not None,
                     "profile_sizes_L2": len(levels[2]), "L3_members_size": [len(V[i]) for i in levels[3]]})

# does (twins_L2, twins_L3) determine the nullity?
table = defaultdict(Counter)
for r in rows_out:
    table[(r["twins_L2"], r["twins_L3"])][r["nullity"]] += 1
print(json.dumps({
    "count": len(rows_out),
    "nullity_distribution": dict(Counter(r["nullity"] for r in rows_out)),
    "table_(twinsL2,twinsL3)_-> nullity counts": {str(k): dict(v) for k, v in table.items()},
    "twins_determine_nullity": all(len(v) == 1 for v in table.values()),
}, indent=2))
