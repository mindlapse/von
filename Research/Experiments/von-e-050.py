#!/usr/bin/env python3
"""VON-E-050 -- extremal matrix rank by width: what is the minimum rank of a set of width w?

VON-E-049 showed nullity = width - rank(A) is tight (nothing above 12 below rank 5). Maximising nullity at width w means
minimising rank(A). The library knows rank x <= rank(A) <= width - 1 (the sandwich), so

    min rank(A) at width w   >=   min{ rank x : |tc x| = w }   >=   log*(w)   (tower bound card_le_tower_of_rank_le),

where the tower is T(0)=1, T(r+1)=2^T(r). Whether the minimum is attained at the tower-inverse is the question.

Measured (F_2 rank, exact): for every width 1..17, the minimum and maximum of rank(A) over all sets below rank 5 of that width, and
the minimum set rank. Compared against the tower inverse.
"""
import json
from itertools import combinations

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

def rank_F2(rows):
    ncols = len(rows[0]) if rows else 0
    rs = [sum((1 << j) for j, v in enumerate(r) if v % 2) for r in rows]
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, len(rs)) if (rs[i] >> c) & 1), None)
        if piv is None: continue
        rs[r], rs[piv] = rs[piv], rs[r]
        for i in range(len(rs)):
            if i != r and (rs[i] >> c) & 1:
                rs[i] ^= rs[r]
        r += 1
        if r == len(rs): break
    return r

tower = [1]
for _ in range(6):
    tower.append(2 ** min(tower[-1], 20))
def tower_inv(w):
    r = 0
    t = 1
    while t < w:
        t = 2 ** min(t, 20)
        r += 1
    return r

sets = all_sets_below_rank(5)
byt = {}
for x in sets:
    A = sorted(tc(x), key=rank)
    n = len(A)
    rq = rank_F2([[1 if (A[i] in A[j]) else 0 for j in range(n)] for i in range(n)])
    d = byt.setdefault(n, {"minrank": 99, "maxrank": -1, "min_set_rank": 99, "count": 0})
    d["minrank"] = min(d["minrank"], rq)
    d["maxrank"] = max(d["maxrank"], rq)
    d["min_set_rank"] = min(d["min_set_rank"], rank(x))
    d["count"] += 1

rows = []
for w in sorted(byt):
    d = byt[w]
    rows.append({"width": w, "count": d["count"], "min_rank": d["minrank"], "max_rank": d["maxrank"],
                 "max_nullity": w - d["minrank"], "min_set_rank": d["min_set_rank"],
                 "tower_inv": tower_inv(w),
                 "min_rank_eq_set_rank": d["minrank"] == d["min_set_rank"]})
print(json.dumps(rows, indent=1))
