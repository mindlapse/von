#!/usr/bin/env python3
"""VON-E-063 -- the exact truncation: nullity(A) = nullity(A[rank < r , rank <= r]), r = highest repeated level.

Diagnosis of VON-E-062: the weightlessness descent stops at the highest repeated level r, so levels STRICTLY ABOVE r are weightless
but levels BELOW r are not. Hence the exact minor keeps every column of rank <= r (including levels 0 and 1) and every row of rank < r.
Containment both ways:
  (<=) any kernel vector is supported on levels <= r (its top weighted level must be repeated), and the constraints at rank >= r are
       vacuous on it, so it is a kernel vector of the minor;
  (>=) any minor kernel vector extended by zero satisfies every constraint: rows of rank >= r see only weights above r, which are zero.
So the two kernels are equal and the nullity is exactly the minor's. Tested on all 65,536 sets.
"""
import json
from itertools import combinations
from collections import Counter, defaultdict

def all_sets_below_rank(n):
    s = [frozenset()]
    for _ in range(n - 1):
        p = list(s); s = [frozenset(c) for k in range(len(p) + 1) for c in combinations(p, k)]
    return s

def tc(x):
    seen, st = {x}, [x]
    while st:
        a = st.pop()
        for y in a:
            if y not in seen: seen.add(y); st.append(y)
    return seen

_c = {}
def rank(x):
    if x in _c: return _c[x]
    r = 0 if not x else 1 + max(rank(y) for y in x); _c[x] = r; return r

def nullity(rows, cols, V):
    m = [[1 if V[i] in V[j] else 0 for j in cols] for i in rows]
    nc = len(cols); rk = 0
    for c in range(nc):
        p = next((i for i in range(rk, len(m)) if m[i][c] != 0), None)
        if p is None: continue
        m[rk], m[p] = m[p], m[rk]
        pv = m[rk][c]
        for i in range(len(m)):
            if i != rk and m[i][c] != 0:
                f = m[i][c]; m[i] = [x * pv - f * y for x, y in zip(m[i], m[rk])]
        rk += 1
    return nc - rk

agree = disagree = 0; ex = []; norep = 0
for x in all_sets_below_rank(5):
    V = sorted(tc(x), key=rank); n = len(V)
    lev = defaultdict(list)
    for i, v in enumerate(V): lev[rank(v)].append(i)
    nul = nullity(range(n), range(n), V)
    rep = [r for r, L in lev.items() if len(L) >= 2]
    if not rep:
        norep += 1
        if nul != 1 and len(ex) < 3: ex.append(["norepeat_with_nullity_ne_1", nul])
        continue
    r = max(rep)
    rows = [i for i in range(n) if rank(V[i]) < r]
    cols = [i for i in range(n) if rank(V[i]) <= r]
    pred = nullity(rows, cols, V) if rows else nullity([], cols, V)
    if pred == nul: agree += 1
    else:
        disagree += 1
        if len(ex) < 4: ex.append({"n": n, "r": r, "actual": nul, "pred": pred,
                                   "sizes": sorted(len(L) for L in lev.values())})
print(json.dumps({
    "formula": "nullity(A) = nullity(A[rank < r, rank <= r]), r = highest repeated level; nullity = 1 if none",
    "agree": agree, "disagree": disagree, "violations": ex,
    "no_repeat_sets": norep,
    "exact": disagree == 0,
}, indent=2))
