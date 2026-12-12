#!/usr/bin/env python3
"""VON-E-062 -- nullity = |L_r| + nullity(minor): the corrected recursion, over all 65,536 sets.

VON-E-060: on profile (1,1,1,2,2) the nullity is 3 iff a specific 4x4 minor is singular -- a determinant condition, not a size condition.
That suggests the general statement

    nullity(A) = 1 + nullity( A[ rows of rank < r , columns of ranks 2..r ] ),   r = highest repeated level,

with nullity = 1 when no level is repeated. This is a RECURSION, not a closed form -- the right shape, since VON-C-000174 refuted every
formula in the level sizes. Tested here on the whole population.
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

def nullity(rows, cols, get):
    """nullity over Q of the matrix (rows x cols) given by get[r][c] in {0,1}."""
    m = [[get(rr, cc) for cc in cols] for rr in rows]
    n = len(cols); rk = 0
    for c in range(n):
        p = next((i for i in range(rk, len(m)) if m[i][c] != 0), None)
        if p is None: continue
        m[rk], m[p] = m[p], m[rk]
        pv = m[rk][c]
        for i in range(len(m)):
            if i != rk and m[i][c] != 0:
                f = m[i][c]; m[i] = [ (x * pv - f * y) for x, y in zip(m[i], m[rk]) ]
        rk += 1
    return n - rk

agreeA = disagreeA = 0; agreeB = disagreeB = 0; exA = []; exB = []
norepeat = 0
for x in all_sets_below_rank(5):
    V = sorted(tc(x), key=rank)
    n = len(V)
    lev = defaultdict(list)
    for i, v in enumerate(V): lev[rank(v)].append(i)
    rep = [r for r, L in lev.items() if len(L) >= 2]
    get = lambda i, j: 1 if V[i] in V[j] else 0
    nul = nullity(range(n), range(n), get)
    if not rep:
        norepeat += 1
        if nul != 1: norepeat += 1000   # sentinel: a no-repeat set with nullity != 1 would show as a big number
        continue
    r = max(rep)
    rows = [i for i in range(n) if rank(V[i]) < r]
    colsA = [i for i in range(n) if 2 <= rank(V[i]) <= r]                    # variant A: all levels 2..r
    colsB = [i for i in range(n) if rank(V[i]) <= r and len(lev[rank(V[i])]) >= 2] + \
            [i for i in range(n) if rank(V[i]) == r]                          # variant B: repeated levels <= r
    base = len(lev[r])
    pA = base + (nullity(rows, colsA, get) if rows and colsA else 0)
    pB = base + (nullity(rows, colsB, get) if rows and colsB else 0)
    if pA == nul: agreeA += 1
    elif len(exA) < 3: exA.append([nul, pA, tuple(sorted(len(L) for L in lev.values()))])
    if pB == nul: agreeB += 1
    elif len(exB) < 3: exB.append([nul, pB, tuple(sorted(len(L) for L in lev.values()))])
    if pA != nul: disagreeA += 1
    if pB != nul: disagreeB += 1

print(json.dumps({
    "no_repeat_sets": norepeat if norepeat < 1000 else norepeat - 1000,
    "no_repeat_all_nullity_1": norepeat < 1000,
    "formula": "nullity = |L_r| + nullity(minor)",
    "variantA_agree": agreeA, "variantA_disagree": disagreeA, "variantA_examples": exA,
    "variantB_agree": agreeB, "variantB_disagree": disagreeB, "variantB_examples": exB,
}, indent=2))